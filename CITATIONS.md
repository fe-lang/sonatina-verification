# Citations & Source Provenance

Primary literature, pinned external Lean packages, and SHA-256 provenance of
the source PDF files referenced across Sonatina v2.

## Pinned Lean Dependencies

Exact revisions are pinned in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json):
- **`EVMLean`**: Executable EVM semantics (`Ethereum.EVM.Ξ`, `X`, `Xstep`, `D_J`).
- **`EquiVM`**: Stele frontend AST/interpreter (`Stele.*`) and EVMLean step lemmas (`Reasoning.*`).

## Core architectural sources

| Source | Cited for |
| --- | --- |
| A. C. Lawrence, *Optimizing Compilation with the Value State Dependence Graph*, University of Cambridge Computer Laboratory Technical Report UCAM-CL-TR-705, 2007 | Flat VSDG (§2.6) and PDG-equivalent RVSDG (§5.5) dependence structure, gating/demand conditions & `γ`-ordering (Ch. 3), operator sharing (Fig. 5.2) vs. u-VSDG reuse/tail sharing (Figs. 5.6–5.7, §5.2–5.3), loop cuts & Figs. 5.8–5.10 (§5.4), and split-state chunk sketch / explicit `γ` exception guarding (App. B.6–B.7) |
| N. Reissmann, J. C. Meyer, H. Bahmann, M. Själander, *RVSDG: An Intermediate Representation for Optimizing Compilers*, ACM TACO 17(1), 2020 | Structured `γ`/`θ`/`λ` RVSDG regions |
| M. Román, P. Sobociński, *String Diagrams for Premonoidal Categories*, Logical Methods in Computer Science 21(2), pp. 9:1–9:20, 2025 (DOI: `10.46298/LMCS-21(2:9)2025`) | Premonoidal/effectful categories via runtime wire `R`, pure centrality, and single-location algebraic global-state laws (`get-get`, `put-get`, `put-put`, `get-put`, `get-discard`, §4) |
| G. Kondyrev, D. I. Spivak, *The Compact Double Category `Int(Poly_★)` Models Control Flow and Data Transformations*, arXiv:2509.05462v2, 2025/2026 | Layer 2 `Int(Poly_★)` + `Para_×` open control-flow wiring diagrams, box pairs `(p⁻, p⁺)`, commutative-monoid branch-merge supply `∇_a`, bypass polynomials, and operational trajectory adequacy |
| C. B. Aberlé, *Compositional Program Verification with Polynomial Functors in Dependent Type Theory*, arXiv:2604.01303, 2026 | `Poly`/`Container`, `Free`, `DepPoly` (polynomial Hoare triples), `FreeDep`, `⇒Dep`, `◦Dep`/`compDep`, `Mealy`/`DepMealy`, `State`/`Invariant`, and parallel sum `∥` |
| A. Rouvoet, C. B. Poulsen, R. Krebbers, E. Visser, *Intrinsically-Typed Definitional Interpreters for Linear, Session-Typed Languages*, Proc. ACM SIGPLAN Int. Conf. on Certified Programs and Proofs (CPP), pp. 284–298, 2020 | Origin of proof-relevant separation algebras (`PRSA`), shallowly embedded proof-relevant separation logic (`∗`, `−∗`), `Market` transformer, `Conj`, and strong monads (`_=<<_` + strength) |
| A. Rouvoet, R. Krebbers, E. Visser, *Intrinsically Typed Compilation with Nameless Labels*, Proc. ACM Program. Lang. 5 (POPL), Article 22, pp. 22:1–22:28, 2021 | Co-contextual label interfaces `K = E ⥮ I`, ternary `_•_≃_` (`comp` via `Binds`/`⊔`/`∪`), `Export`/`Import` modalities, `IStar`, and intrinsically typed nameless `Bytecode` |
| A. J. Rouvoet, *Correct by Construction Language Implementations*, PhD Dissertation, TU Delft, Oct. 2021 (ISBN 978-94-6384-256-3) | Expanded PRSA/separation-logic foundation (Ch. 4: generalized list separation, `Market`, `Conj`) and nameless label PRSA proof (Ch. 5: `BagSplit` Fig. 5.9, generic `Intf R` proof via `cross-split`, inverse `cross-split`, and positivity §5.5) |
| J. C. Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures*, LICS 2002; P. O'Hearn, J. Reynolds, H. Yang, *Local Reasoning about Programs that Alter Data Structures*, CSL 2001; C. Calcagno, P. O'Hearn, H. Yang, *Local Action and Abstract Separation Logic*, LICS 2007 | Separation logic, iterated separating conjunction, local actions, and the frame rule |
| G. Tan, A. W. Appel, *A Compositional Logic for Control Flow*, VMCAI 2006 | Multi-entry/multi-exit open code fragments and linking rules |
| G. Wood, *Ethereum: A Secure Decentralised Generalised Transaction Ledger* (Ethereum Yellow Paper), §9 & Appendices G–H; V. Buterin, *EIP-170: Contract Code Size Limit*, 2016; V. Buterin, M. Swende, *EIP-2929: Gas Cost Increases for State Access Opcodes*, 2020 | EVM execution model, `D_J` valid jump destinations, 24,576-byte code-size limit, quadratic memory expansion gas, and `SLOAD`/`SSTORE` gas schedule |

## Source file provenance (SHA-256)

The repository does not distribute these PDF files. Each row identifies the
exact file version to which section and page citations refer:

| Source | File | SHA-256 |
| --- | --- | --- |
| [Lawrence, UCAM-CL-TR-705, 2007](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf) | PDF | `94342fb7e365ef9fcb46093026bbf175a5c5d72dafe9fc32474c9272239f86a6` |
| [Rouvoet–Krebbers–Visser, POPL 2021](https://doi.org/10.1145/3434303) | PDF | `e26bce5633d42748bb1fc65716c62833baf47179ae5e1e1f73d41cdf5f90fc01` |
| Rouvoet, TU Delft PhD Dissertation, Oct. 2021 (`ISBN 978-94-6384-256-3`) | PDF | `843c9ca2c9063dd5568a7048441bde909b69e3af2705962324496eb6385905c7` |
| [Kondyrev–Spivak, arXiv:2509.05462v2, 2025/2026](https://arxiv.org/abs/2509.05462) | PDF | `4a0aa6a89a2232ae58251d78ab2aa13179ea8eb8b2351a09be5bea2e9905d07e` |
| [Román–Sobociński, LMCS 21(2), 2025](https://doi.org/10.46298/LMCS-21(2:9)2025) | PDF | `8d34da8f010f438e5ff0d0791a3dc338204c55d08ee591a4a18287d193902711` |
| [Aberlé, arXiv:2604.01303, 2026](https://arxiv.org/abs/2604.01303) | PDF | `141104295f3e3ce4602e55c6166cc7fb1e2e59ff94f5fb1687b2d366da23485c` |

## Additional reference files (SHA-256)

Related published works recorded as background references (no construction is
taken directly from these files):

| Reference | SHA-256 |
| --- | --- |
| [Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures*, LICS 2002](https://ieeexplore.ieee.org/document/1029817) | `3a7c29471c4764448bb86d7d58d799dccf34b2757e3d519d301c97209089fdd3` |
| [Jeffrey, *Premonoidal categories and a graphical view of programs*, 1997](https://asaj.org/papers/premonA.pdf) (copy without appendix) | `c7ee5e5c8ec0955dbd9966f71c6410fd6a69bf2c4b54987a0c6867280cefe989` |
| [Benton–Hyland, *Traced premonoidal categories*, 2003](https://www.numdam.org/item/ITA_2003__37_4_273_0.pdf) | `667e8831335536d7c1bee779ff47a9395467687fb64e48734e2cb5104e9bf81f` |
| [Hasegawa, *The uniformity principle on traced monoidal categories*, 2004](https://www.kurims.kyoto-u.ac.jp/~hassei/papers/prims04.pdf) | `8bd9f31179baecd85e2d99c45ec839ac2ea23707b6ee62d8a7ab41ed6c4221d0` |
| [Staton, *Freyd categories are enriched Lawvere theories*, 2014](https://www.cs.ox.ac.uk/people/samuel.staton/papers/freyd-lawvere-2014.pdf) (author's preprint) | `695c134459b17486232f6c0eb6728a2757088a581386a8615c6a283a3fae47e2` |
| [Goncharov–Milius–Rauch, *Complete Elgot monads and coalgebraic resumptions*, arXiv:1603.02148, 2016](https://arxiv.org/abs/1603.02148) | `12e91f09ff94c59f13a3fb1ca3fcbd30ff0a93e22213c1356348dfe6f3ff2468` |
| [Goncharov–Schröder–Rauch–Piróg, *Guarded and unguarded iteration for generalized processes*, arXiv:1712.09574, 2019](https://arxiv.org/abs/1712.09574) | `3db24b769a6ccabe33c8c470847e756d20b3d715048addffd60bf7a6aa27a0ae` |
| [Bonchi–Di Giorgio–Santamaria, *Deconstructing the calculus of relations with tape diagrams*, arXiv:2210.09950, 2022](https://arxiv.org/abs/2210.09950) | `527caeb8235037f87b9e85809680f891e6e94df656e8fbf1bed3541ef147810c` |
| [Bonchi–Di Giorgio–Di Lavore, *A diagrammatic algebra for program logics*, arXiv:2410.03561, 2024](https://arxiv.org/abs/2410.03561) | `c33d257b9db7fbe5c3642d224e372768898be389c5e1a31aa14010a08da85e84` |
| [Ghalayini–Krishnaswami, *The denotational semantics of SSA*, arXiv:2411.09347v2, 2024](https://arxiv.org/abs/2411.09347v2) | `d04c46f9b4e5084414c003acfdb86f7c2506787e026d9df1685722c603c5143e` |
| [Bonchi–Cioffo–Di Giorgio–Di Lavore, *Tape diagrams for monoidal monads*, arXiv:2503.22819, 2025](https://arxiv.org/abs/2503.22819) | `76f1f158afc51fd8135c72da463f5dac3b5dbc6cf8392878bfcc178a890df9a0` |
| [Bonchi–Di Giorgio–Di Lavore, *A diagrammatic basis for computer programming*, arXiv:2512.07240, 2025](https://arxiv.org/abs/2512.07240) | `e9adf578697d87b09fc0b7339b0e0fd6f95fe304d7efbb197383d20aa868f319` |
