# Reproduction record

We checked the strategy and proof in a fresh directory on a Linux x86-64 CPU server. [The build log](cold.log) records the build archive's checksum. The release ZIP has updated documentation; all proof sources, checkers, strategy bytes and example data match the verified build byte for byte. Use the [release checksum](../SHA256SUMS) for the download.

| Check | Result | Evidence |
| --- | --- | --- |
| Standalone C++17 replay | 36.457 s, 49,648,962 explicit Black records after H8, guaranteed by ply 81 | [output](cpp.log) |
| C++ and Lean 4.33.0, 4 jobs | 133.90 s including C++, exit 0 | [build](cold.log), [timing](cold.time) |
| Fresh declaration replay | 82.43 s, exit 0 | [timing](cold.time) |
| 16 small Lean examples | no failures | [output](examples.log), [source](../proof/Checks.lean) |
| Example line and 35 reply classes | both CSVs reproduced byte for byte | [output](trace.log), [procedure](../proof/EXAMPLE.md) |
| Mutations of actual proof data or deadline | 1 positive C++ control, 7 C++ and 3 Lean rejections | [output](reject.log), [script](reject81.py) |

The [axiom report](axioms.log) audits nine general theorems and seven results. The latter all share the same 35 compiler-backed evaluations. [pieces.json](pieces.json) records their offsets and hashes. The optional fresh replay does not rerun those evaluations:

```sh
# Run in proof/ immediately after build.py all
LEAN_PATH=. LEAN_NUM_THREADS=1 leanchecker --fresh -v Victory
```

### Repeat the real-data rejection tests

From the repository root after completing the full build in `proof/`:

```sh
mkdir negative-scratch
cd negative-scratch
python3 -IBSO ../audit/reject81.py ../proof
```

Use a new empty scratch directory. This writes only experimental files there. The script checks for specific error messages, so compilation errors and timeouts fail the test. The H9 deadline test checks that the supplied strategy is rejected at 79 plies.
