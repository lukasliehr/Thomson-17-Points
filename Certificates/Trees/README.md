# Finite ledger for the diagonal comparison

All margins in this file are measured against the exact rational ceiling $U=106.050404829$. The table reproduces the [generated ledger](ledger.txt) with links for this repository. The raw ledger preserves the paths used during the original check. The [full replay](../README.md) checks the inequalities and proves coverage.

The [28 direct marked trees](pilot.json) have **488,945** energy leaves. Their least margin is $118876477107/8589934592000000000$. Records with zero leaves provide no exclusions.

The remaining 51 marked domains are covered by 21 full graph trees. The identifiers count nonempty additions in the order of the [graph list](../Graphs/screen/targets.json), starting with zero. Each row links to the data needed to regenerate one tree. The pruning column counts boxes with no compatible maximum or a geometric contradiction. The depth of the full root is zero.

| Graph | Remaining marks | Nodes | Energy leaves | Pruned | Max depth | Least margin over $U$ |
|---|---|---:|---:|---:|---:|---:|
| [0](complete/g00.json) | e8, v26, v9 | 563,357 | 281,679 | 0 | 100 | 5.10994e-09 |
| [2](complete/g02.json) | e29, e6, v7 | 4,475,901 | 2,237,951 | 0 | 132 | 3.24179e-10 |
| [3](complete/g03.json) | e12, e4, v5 | 7,465,581 | 3,732,791 | 0 | 135 | 6.85476e-10 |
| [4](complete/g04.json) | e27, e3, v4 | 623,693 | 311,847 | 0 | 129 | 1.14223e-08 |
| [5](complete/g05.json) | e36, e7, v25, v8 | 1,200,937 | 600,469 | 0 | 121 | 1.08679e-09 |
| [6](complete/g06.json) | e9, v10 | 888,971 | 444,486 | 0 | 115 | 1.57064e-09 |
| [9](complete/g09.json) | e13, e14, v12, v14 | 2,777,595 | 1,388,798 | 0 | 134 | 4.92847e-11 |
| [10](complete/g10.json) | e16, v15 | 6,430,765 | 3,215,383 | 0 | 148 | 3.93074e-10 |
| [11](complete/g11.json) | e28, e32, e5, v6 | 1,542,105 | 771,053 | 0 | 145 | 2.41643e-10 |
| [13](complete/g13.json) | e11, e2, e34, v3 | 2,567,901 | 1,283,951 | 0 | 154 | 4.57193e-10 |
| [14](complete/g14.json) | e37, v24 | 1,082,451 | 541,226 | 0 | 149 | 8.76697e-10 |
| [15](complete/g15.json) | e1, e35, v2 | 738,169 | 369,085 | 0 | 138 | 6.30843e-09 |
| [18](complete/g18.json) | e20 | 189,401 | 94,701 | 0 | 112 | 4.50031e-08 |
| [20](complete/g20.json) | e10, v11 | 1,875,027 | 937,514 | 0 | 156 | 2.53921e-10 |
| [21](complete/g21.json) | e15, e40, v13 | 2,549,755 | 1,274,878 | 0 | 162 | 1.32503e-10 |
| [23](complete/g23.json) | e33 | 210,261 | 105,131 | 0 | 163 | 1.77976e-08 |
| [24](complete/g24.json) | e24 | 349,303 | 174,652 | 0 | 159 | 5.48079e-09 |
| [25](complete/g25.json) | e0, v1 | 262,359 | 131,180 | 0 | 156 | 4.02082e-09 |
| [26](complete/g26.json) | e41, v23 | 393,481 | 196,741 | 0 | 158 | 4.81663e-09 |
| [27](complete/g27.json) | e38 | 622,035 | 310,968 | 50 | 180 | 9.88338e-10 |
| [30](complete/g30.json) | e23 | 145,959 | 72,980 | 0 | 128 | 1.12363e-09 |
| **Total** | **51** | **36,955,007** | **18,477,464** | **50** | **180** | **4.92847e-11** |

The exact least energy margin in these 21 trees is $423352107/8589934592000000000$. Decimal entries in the table are for orientation. The maximum condition excludes all 50 pruned leaves. The angular bounds tighten intervals before the energy tests.

The verifier expands 4,772 fragments with no pending subtree. The initial fragments use the maximum implications alone on 1,700,000 nodes. Subsequent fragments include the angular propagation. The full binary tree identity is 36,955,007 + 21 = 2 × (18,477,464 + 50).

The two middle-band passes use **18,966,409** energy leaves in total. With the earlier 600,679 graph subdivision leaves and 390,658 upper-band leaves this gives **19,957,746** successful energy leaves in these four stages. This number excludes single-box graph tests, polynomial subdivisions within separate stationary inequalities and internal nodes. No computational timing enters an acceptance test.
