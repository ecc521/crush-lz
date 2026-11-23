// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0
//! Single-thread LZRAVEN throughput, one engine per process.
//!
//!   bench enc <ours|apple> <level> <reps> files...
//!   bench dec <ours|apple> <ours|apple> <level> <reps> files...
//!
//! Each file is compressed whole. `enc` times the encoder and checks that
//! both decoders restore its output; `dec` times one decoder (first engine)
//! on streams made by the second engine (`level` applies to `ours`).
//! Reports the best and median rep in MB/s (10^6 bytes) of uncompressed data.

#[cfg(target_os = "macos")]
mod apple {
    use std::os::raw::c_void;

    #[link(name = "compression")]
    unsafe extern "C" {
        fn compression_encode_buffer(d: *mut u8, dn: usize, s: *const u8, sn: usize, scratch: *mut c_void, algo: u32) -> usize;
        fn compression_decode_buffer(d: *mut u8, dn: usize, s: *const u8, sn: usize, scratch: *mut c_void, algo: u32) -> usize;
    }
    const LZRAVEN: u32 = 0xD05;

    pub fn enc(dst: &mut [u8], src: &[u8]) -> usize {
        // SAFETY: buffers valid for their lengths; NULL scratch is allowed.
        unsafe { compression_encode_buffer(dst.as_mut_ptr(), dst.len(), src.as_ptr(), src.len(), std::ptr::null_mut(), LZRAVEN) }
    }

    pub fn dec(dst: &mut [u8], src: &[u8]) -> usize {
        // SAFETY: buffers valid for their lengths; NULL scratch is allowed.
        unsafe { compression_decode_buffer(dst.as_mut_ptr(), dst.len(), src.as_ptr(), src.len(), std::ptr::null_mut(), LZRAVEN) }
    }
}

#[cfg(target_os = "macos")]
fn main() {
    use std::time::Instant;

    let a: Vec<String> = std::env::args().collect();
    let usage = "bench enc <ours|apple> <level> <reps> files... | bench dec <ours|apple> <ours|apple> <level> <reps> files...";
    let (mode, dec_engine, src_engine, rest) = match a.get(1).map(String::as_str) {
        Some("enc") if a.len() > 5 => ("enc", "", a[2].clone(), &a[3..]),
        Some("dec") if a.len() > 6 => ("dec", a[2].as_str(), a[3].clone(), &a[4..]),
        _ => {
            eprintln!("{usage}");
            std::process::exit(2);
        }
    };
    let level = lzraven::Level(rest[0].parse().expect("level"));
    let reps: usize = rest[1].parse().expect("reps");
    let files: Vec<Vec<u8>> = rest[2..].iter().map(|f| std::fs::read(f).expect(f)).collect();
    let total: usize = files.iter().map(Vec::len).sum();

    let encode = |src: &[u8]| -> Vec<u8> {
        if src_engine == "apple" {
            let mut d = vec![0u8; src.len() + src.len() / 8 + 4096];
            let n = apple::enc(&mut d, src);
            assert!(n > 0);
            d.truncate(n);
            d
        } else {
            lzraven::compress(src, level).expect("compress")
        }
    };

    let mut times = Vec::new();
    let streams: Vec<Vec<u8>>;
    if mode == "enc" {
        let mut last = Vec::new();
        for _ in 0..reps {
            let t = Instant::now();
            last = files.iter().map(|f| encode(f)).collect();
            times.push(t.elapsed().as_secs_f64());
        }
        streams = last;
        for (f, s) in files.iter().zip(&streams) {
            assert_eq!(&lzraven::decompress(s).expect("our decoder"), f, "our decoder mismatch");
            let mut d = vec![0u8; f.len() + 1];
            assert_eq!(apple::dec(&mut d, s), f.len(), "Apple decoder length");
            assert_eq!(&d[..f.len()], &f[..], "Apple decoder mismatch");
        }
    } else {
        streams = files.iter().map(|f| encode(f)).collect();
        let mut bufs: Vec<Vec<u8>> = files.iter().map(|f| vec![0u8; f.len()]).collect();
        for _ in 0..reps {
            let t = Instant::now();
            for (s, d) in streams.iter().zip(bufs.iter_mut()) {
                let n = if dec_engine == "apple" { apple::dec(d, s) } else { lzraven::decompress_into(d, s).expect("decode") };
                assert_eq!(n, d.len());
            }
            times.push(t.elapsed().as_secs_f64());
        }
        for (f, d) in files.iter().zip(&bufs) {
            assert_eq!(f, d, "decode mismatch");
        }
    }

    if std::env::var_os("BENCH_PERFILE").is_some() {
        for (f, s) in rest[2..].iter().zip(&streams) {
            let mut h = 8;
            let mut fl = Vec::new();
            while h + 4 <= s.len() {
                let w = u32::from_le_bytes(s[h..h + 4].try_into().unwrap());
                if w < 0x1000 {
                    break;
                }
                fl.push(format!("{:x}", w & 0xFFF));
                h += 4 + (w >> 12) as usize;
            }
            println!("{:>8} {:<12} {}", s.len(), fl.join(","), f.rsplit('/').next().unwrap());
        }
    }
    let comp: usize = streams.iter().map(Vec::len).sum();
    times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mbs = |t: f64| total as f64 / t / 1e6;
    let what = if mode == "enc" {
        format!("enc {src_engine}:{}", level.0)
    } else {
        format!("dec {dec_engine} <- {src_engine}:{}", level.0)
    };
    println!(
        "{what:<24} raw={:.1}MB saved={:.3}% best={:.2}MB/s median={:.2}MB/s",
        total as f64 / 1e6,
        100.0 * (1.0 - comp as f64 / total as f64),
        mbs(times[0]),
        mbs(times[times.len() / 2])
    );
}

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("bench needs macOS libcompression");
}
