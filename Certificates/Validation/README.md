# Validation

The [complete replay](verification.log) of the repository layout passed on 16 December 2026 with exit status zero. The [timing output](timing.txt) covers the command **bash Certificates/verify.sh 18** on an AMD EPYC 9355P, including compilation and fresh graph generation. Both output streams are included, with the two machine-specific working directories replaced by placeholders.

| Measurement | Result |
| --- | ---: |
| Elapsed time | 1 h 21 min 38.232 s |
| User CPU time | 12 h 28 min 40.992 s |
| System CPU time | 16.450 s |
| Graph records initially generated | 29,713,089 |
| Graph records satisfying the structural filters | 10,883,461 |
| Graphs requiring the final diagonal argument | 33 |
| Cases left after all tests | 0 |

The run used CPython 3.12.16, NumPy 2.5.5, python-flint 0.8.0, gmpy2 2.3.2 and GCC/G++ 15.3.0 on little-endian Linux. The elapsed time depends on CPU availability. It excludes discovery of the inequalities and exploratory computations.

An [earlier replay](https://github.com/lukasliehr/Thomson-17-Points/blob/1a0804956be6b854f3613b0f569b3c88b539ee82/Certificates/Validation/timing.txt) of the original proof layout took 1 h 52 min 47.803 s with 18 workers on the same machine. The two runs used the same 167 files identified by the [staged input hashes](../Reference/inputs.sha256). The repository driver verifies those hashes after arranging the data in the relative paths expected by the programs. The [distribution manifest](../MANIFEST.sha256) covers the checker sources, staged manifest, certificate data and entry point. Documentation and transcripts are outside the mathematical acceptance path.

## Isolated environment check

In a separate test, micromamba 2.10.0 created an isolated environment from the [49 pinned packages](conda-linux-64.txt) using a local package cache. The test rebuilt the graph generator, the rank library and the three libraries used for the middle range. The executable code sections of those three libraries matched the ones used by the full replay. The isolated test also checked all 75,584 Bernstein table entries and reproduced the 145,959 nodes and 72,980 energy leaves of [group 30](../Trees/complete/g30.json). This was a toolchain test on one graph. The full run above used the original environment.

## Finite comparisons

| Stage | Complete trees | Energy leaves |
| --- | ---: | ---: |
| Labelled graph subdivisions | 2,205 | 600,679 |
| Three upper bands for 79 patterns | 237 | 390,658 |
| Direct marked comparisons | 28 | 488,945 |
| Grouped graphs | 21 | 18,477,464 |
| **Total** | **2,491** | **19,957,746** |

The grouped trees also contain 50 leaves excluded by the necessary conditions on a maximizing diagonal. The [ledger](../Trees/README.md) records each graph, its remaining marks and its least certified margin. In particular the 21 grouped trees satisfy the full binary tree identity

```math
36\,955\,007 + 21 = 2(18\,477\,464 + 50).
```

The verifier additionally checks every internal cut, both children and the transfer of all pending subtrees. This identity is a consistency check. It cannot replace those operations.

## Reproduction

Run **bash Certificates/verify.sh 18** at the repository root with the [specified dependencies](../README.md#requirements). The numerical proposal code may behave differently on another compiler or processor. A successful reproduction requires all strict bounds, domain and coverage checks to pass. The log records the completed calculation. It is not read as a proof input.
