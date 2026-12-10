# Citations & Source Provenance

Primary literature, pinned external Lean packages, and SHA-256 provenance of
the source PDFs and TeX archives referenced across Sonatina v2.

## Pinned Lean dependencies

Configured in [lakefile.toml](../lakefile.toml) and [lake-manifest.json](../lake-manifest.json):

| Package | Repository | Pinned revision | Role |
| --- | --- | --- | --- |
| `EVMLean` | `https://github.com/lefterislazar/EVMLean.git` | `fd4f5e6d6d6b4a18eb73f5a71ae2df909ac2b542` | Executable EVM semantics (`Ethereum.EVM.Ξ`, `X`, `Xstep`, `D_J`) |
| `EquiVM` | `https://github.com/argotorg/EquiVM.git` | `fc74a6466b92113a6fe16d577de0f553ee46f7cf` | Stele frontend AST/interpreter (`Stele.*`) and EVMLean step lemmas (`Reasoning.*`) |

## Core architectural sources

| Source | Cited for |
| --- | --- |
| A. C. Lawrence, *Optimizing Compilation with the Value State Dependence Graph*, University of Cambridge Computer Laboratory Technical Report UCAM-CL-TR-705, 2007 | VSDG/RVSDG dependence structure, pure demand & `γ`-ordering (Ch. 3), reuse vs. tail sharing & Figs. 5.2, 5.6, 5.7 (Ch. 5), loop cuts & Figs. 5.8–5.10 (§5.4), and split state chunks / exception guarding (App. B.6–B.7) |
| N. Reissmann, J. C. Meyer, H. Bahmann, M. Själander, *RVSDG: An Intermediate Representation for Optimizing Compilers*, ACM TACO 17(1), 2020 | Structured `γ`/`θ`/`λ` RVSDG regions |
| M. Román, P. Sobociński, *String Diagrams for Premonoidal Categories*, arXiv:2305.06075, 2023 | Premonoidal semantics, pure centrality, and algebraic global-state laws (`get-get`, `put-get`, `put-put`, `get-put`, `get-discard`) |
| K. Kondyrev, D. I. Spivak, *The Compact Double Category `Int(Poly_*)` Models Control Flow and Data Transformations*, arXiv:2509.05462, 2025 | Layer 2 `Int(Poly_★)` + `Para_×` open control-flow wiring diagrams, polynomial boundaries, tail sharing `∇`, bypass polynomials, and operational trajectories |
| C. B. Aberlé, *Compositional Program Verification with Polynomial Functors in Dependent Type Theory*, arXiv:2604.01303, 2026 | `Container`, `Free`, `DepPoly`, `FreeDep`, `ImplDep`, `VerifiedImpl.trans`, `Machine`, and `(plain, verification)` pairs |
| A. Rouvoet, R. Krebbers, E. Visser, *Intrinsically Typed Compilation with Nameless Labels*, Proc. ACM Program. Lang. 5 (POPL), 2021 | Proof-relevant separation algebras (`PRSA`), bag-based co-contextual label interfaces `K = (E, I)` and four-relation `Comp`, `Export`/`Import` modalities, `IStar`, and intrinsically typed `Bytecode` |
| J. C. Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures*, LICS 2002; P. O'Hearn, J. Reynolds, H. Yang, *Local Reasoning about Programs that Alter Data Structures*, CSL 2001; C. Calcagno, P. O'Hearn, H. Yang, *Local Action and Abstract Separation Logic*, LICS 2007 | Separation logic, iterated separating conjunction (`Stars`), local actions, and the frame rule |
| G. Tan, A. W. Appel, *A Compositional Logic for Control Flow*, VMCAI 2006 | Multi-entry/multi-exit open code fragments and linking rules (`FragmentLink`) |
| G. Wood, *Ethereum: A Secure Decentralised Generalised Transaction Ledger* (Ethereum Yellow Paper), §9 & Appendices G–H; V. Buterin, *EIP-170: Contract Code Size Limit*, 2016; V. Buterin, M. Swende, *EIP-2929: Gas Cost Increases for State Access Opcodes*, 2020 | EVM execution model, `D_J` valid jump destinations, 24,576-byte code-size limit, quadratic memory expansion gas, and `SLOAD`/`SSTORE` gas schedule |

## Source file provenance (SHA-256)

The repository does not distribute these PDF/TeX files. Each row identifies the
exact file version to which section and page citations refer:

| Source | File | SHA-256 |
| --- | --- | --- |
| [Lawrence, UCAM-CL-TR-705, 2007](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf) | PDF | `94342fb7e365ef9fcb46093026bbf175a5c5d72dafe9fc32474c9272239f86a6` |
| [Kondyrev–Spivak, arXiv:2509.05462, 2025](https://arxiv.org/abs/2509.05462) | `int-poly-control.tex` (TeX source) | `291c7032c7712680713b8b17c48059fc3f825348834216eaff3f6a0b22ae1588` |
| [Román–Sobociński, arXiv:2305.06075, 2023](https://arxiv.org/abs/2305.06075) | `arxivmain.tex` (TeX source) | `22ab11b9277b5bd4acef1dc282957441308679a054d94cdd0d741eb84ae4a855` |
| [Aberlé, arXiv:2604.01303, 2026](https://arxiv.org/abs/2604.01303) | `paper-eptcs.tex` (TeX source) | `297915e3565d0e9c782ac2552d4963dbc0b9bb88ede4752f73e518611f4aefc2` |

## Additional reference files (SHA-256)

Related published works recorded as background references (no construction is
taken directly from these files):

| Reference | SHA-256 |
| --- | --- |
| [Jeffrey, *Premonoidal categories and a graphical view of programs*, 1997](https://asaj.org/papers/premonA.pdf) (copy without appendix) | `c7ee5e5c8ec0955dbd9966f71c6410fd6a69bf2c4b54987a0c6867280cefe989` |
| [Benton–Hyland, *Traced premonoidal categories*, 2003](https://www.numdam.org/item/ITA_2003__37_4_273_0.pdf) | `667e8831335536d7c1bee779ff47a9395467687fb64e48734e2cb5104e9bf81f` |
| [Hasegawa, *The uniformity principle on traced monoidal categories*, 2004](https://www.kurims.kyoto-u.ac.jp/~hassei/papers/prims04.pdf) | `8bd9f31179baecd85e2d99c45ec839ac2ea23707b6ee62d8a7ab41ed6c4221d0` |
| [Staton, *Freyd categories are enriched Lawvere theories*, 2014](https://www.cs.ox.ac.uk/people/samuel.staton/papers/freyd-lawvere-2014.pdf) (author's preprint) | `695c134459b17486232f6c0eb6728a2757088a581386a8615c6a283a3fae47e2` |
| [Goncharov–Milius–Rauch, *Complete Elgot monads and coalgebraic resumptions*, arXiv:1603.02148, 2016](https://arxiv.org/abs/1603.02148) | `12e91f09ff94c59f13a3fb1ca3fcbd30ff0a93e22213c1356348dfe6f3ff2468` |
| [Goncharov–Schröder–Rauch–Piróg, *Guarded and unguarded iteration for generalized processes*, arXiv:1712.09574, 2019](https://arxiv.org/abs/1712.09574) | `3db24b769a6ccabe33c8c470847e756d20b3d715048addffd60bf7a6aa27a0ae` |
| [Bonchi–Di Giorgio–Santamaria, *Deconstructing the calculus of relations with tape diagrams*, arXiv:2210.09950, 2022](https://arxiv.org/abs/2210.09950) | `527caeb8235037f87b9e85809680f991e6e94df656e8fbf1bed3541ef147810c` |
| [Bonchi–Di Giorgio–Di Lavore, *A diagrammatic algebra for program logics*, arXiv:2410.03561, 2024](https://arxiv.org/abs/2410.03561) | `c33d257b9db7fbe5c3642d224e372768898be389c5e1a31aa14010a08da85e84` |
| [Ghalayini–Krishnaswami, *The denotational semantics of SSA*, arXiv:2411.09347v2, 2024](https://arxiv.org/abs/2411.09347v2) | `d04c46f9b4e5084414c003acfdb86f7c2506787e026d9df1685722c603c5143e` |
| [Bonchi–Cioffo–Di Giorgio–Di Lavore, *Tape diagrams for monoidal monads*, arXiv:2503.22819, 2025](https://arxiv.org/abs/2503.22819) | `76f1f158afc51fd8135c72da463f5dac3b5dbc6cf8392878bfcc178a890df9a0` |
| [Bonchi–Di Giorgio–Di Lavore, *A diagrammatic basis for computer programming*, arXiv:2512.07240, 2025](https://arxiv.org/abs/2512.07240) | `e9adf578697d87b09fc0b7339b0e0fd6f95fe304d7efbb197383d20aa868f319` |
