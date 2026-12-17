# Citations & Source Provenance

Primary literature, pinned external Lean packages, and SHA-256 provenance of
the source PDF files referenced across Sonatina v2.

## Pinned Lean Dependencies

Exact revisions are pinned in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json):
- **EVMLean** supplies the [Lean specification of EVM execution](https://github.com/lefterislazar/EVMLean/blob/fd4f5e6d6d6b4a18eb73f5a71ae2df909ac2b542/Ethereum/Semantics.lean). `Ethereum.EVM.Ξ` executes code in a supplied environment. `X` and `Xstep` describe iteration and individual steps. The [pinned Cancun schedule](https://github.com/lefterislazar/EVMLean/blob/fd4f5e6d6d6b4a18eb73f5a71ae2df909ac2b542/Ethereum/Wheels.lean) is the target for future refinement of the local machine.
- **EquiVM** supplies [Stele syntax](https://github.com/argotorg/EquiVM/blob/fc74a6466b92113a6fe16d577de0f553ee46f7cf/Stele/Syntax/Basic.lean), a [fuel-indexed interpreter](https://github.com/argotorg/EquiVM/blob/fc74a6466b92113a6fe16d577de0f553ee46f7cf/Stele/Interp.lean) and [refinement relations](https://github.com/argotorg/EquiVM/blob/fc74a6466b92113a6fe16d577de0f553ee46f7cf/Stele/Refine.lean). The `outOfGas` case of `Stele.runtimeRefinementFor` leaves the Stele result unconstrained. A claim about successful execution under sufficient gas must exclude that case.

## Sources for the proposal

The [core design brief](CHARTER.md#core-design-brief) explains how Sonatina uses these works. The [architecture](ARCHITECTURE.md) describes the proposed connections and what remains to prove.

| Source | Relevant passages |
| --- | --- |
| Jad Ghalayini and Neel Krishnaswami, [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2), arXiv:2411.09347v2, 12 December 2024 | [§5.1, pp. 35–36](https://arxiv.org/pdf/2411.09347v2#page=35), Definitions 5.5–5.6 and Proposition 5.7 on Conway iteration and uniformity. §§6.1–6.2 distinguish state and trace interpretations. Sonatina puts continuation on the left and compares finite outcomes. |
| Philipp Schuster, Marius Müller, Klaus Ostermann and Jonathan Immanuel Brachthäuser, [*Compiling Classical Sequent Calculus to Stock Hardware: The Duality of Compilation*](https://doi.org/10.1145/3720507), Proc. ACM Program. Lang. 9 (OOPSLA1), Article 142, 2025 | Page and figure references use the [extended Tübingen technical report](https://pl.cs.uni-tuebingen.de/publications/schuster25compiling.pdf). §2.1, Figs. 1–2 give the sequent calculus. §§2.2–2.3 cover normalization and explicit substitutions. §3, Figs. 3–5 give AxCut and its machine. §4.4.3 illustrates multiple return continuations. |
| Alan C. Lawrence, [*Optimizing compilation with the Value State Dependence Graph*](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf), University of Cambridge Computer Laboratory Technical Report UCAM-CL-TR-705, 2007 | §§1.7.1 and 2.7 on normalization and observable behavior, Fig. 5.6 on reuse and tail sharing, §5.3.1 footnote 9 on source short-circuit information, ch. 8 on selection and Appendices B.6–B.7 on state edges and exception tests. See the [reading guide](docs/vsdg-sequentialization.md). |
| Grigory Kondyrev and David I. Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/abs/2509.05462v2), arXiv:2509.05462v2, 2026 | §2.2, equation 15 on duals and the compact structure. §§3.2–3.3, equations 21, 24 and 27 on wiring, nesting and partial-function interpretation. Proposition 3.10 and Remark 3.11 on merging control. §3.4, Lemma 3.13, equation 29 and Example 3.14 on bypassing. Theorem 4.1 on locally discrete cells. §4.4, Corollary 4.17, Theorem 4.18 and Corollary 4.21 on trajectories and adequacy. |
| C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/abs/2604.01303v1), arXiv:2604.01303v1, 2026 | §§5.1–5.2, Definitions 5.1–5.2 and Theorem 5.3 on dependent specifications, bind and composition. §7 on the projection from verified implementations to Kleisli maps. Appendix A.2 on relational specifications. |
| Conor McBride, [*Everybody’s Got To Be Somewhere*](https://doi.org/10.4204/EPTCS.275.6), MSFP 2018, EPTCS 275, pp. 53–69 | [§5, pp. 58–59](https://arxiv.org/pdf/1807.04085v1#page=6) on pairing a term with a thinning. [§6, pp. 60–61](https://arxiv.org/pdf/1807.04085v1#page=8) on covers, coproducts of thinnings and relevant pairing. |
| A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), PhD dissertation, TU Delft, 2021 | §4.2 pp. 72–74 on co-de Bruijn syntax, §4.4 on proof-relevant separation and separating implication (p. 79), §4.5 pp. 82–86 on syntax as predicates and splitting environments, and §§4.8–4.9 on `impure` (p. 95), dependent separating conjunction (p. 96, Figure 4.8) and `stepFree` (p. 99). §§5.3–5.5 on the label interface algebra and §§5.7–5.9 on bytecode, compilation and assembly. |
| Arjen Rouvoet, Robbert Krebbers and Eelco Visser, [*Intrinsically Typed Compilation with Nameless Labels*](https://doi.org/10.1145/3434303), Proc. ACM Program. Lang. 5 (POPL), Article 22, 2021 | §§3–4 on binding choices, address resolution and proof-relevant separation of interfaces, §5 Fig. 5 on intrinsic co-contextual bytecode and `IStar`, and §7 on assembly. |

## Related work and target specifications

| Source | Topic |
| --- | --- |
| N. Reissmann, J. C. Meyer, H. Bahmann, M. Själander, *RVSDG: An Intermediate Representation for Optimizing Compilers*, ACM TACO 17(1), 2020 | Structured `γ`/`θ`/`λ` RVSDG regions |
| M. Román, P. Sobociński, *String Diagrams for Premonoidal Categories*, Logical Methods in Computer Science 21(2), pp. 9:1–9:20, 2025 (DOI: `10.46298/LMCS-21(2:9)2025`) | Definition 2.5 on pure centrality. Definitions 3.7–3.8 on effectful polygraphs and the runtime wire `R`. Single-location algebraic global-state laws (`get-get`, `put-get`, `put-put`, `get-put`, `get-discard`, §4) |
| A. Rouvoet, C. B. Poulsen, R. Krebbers, E. Visser, *Intrinsically-Typed Definitional Interpreters for Linear, Session-Typed Languages*, Proc. ACM SIGPLAN Int. Conf. on Certified Programs and Proofs (CPP), pp. 284–298, 2020 | Origin of proof-relevant separation algebras (`PRSA`), shallowly embedded proof-relevant separation logic (`∗`, `−∗`), `Market` transformer, `Conj`, and strong monads (`_=<<_` + strength) |
| J. C. Reynolds, *Separation Logic: A Logic for Shared Mutable Data Structures*, LICS 2002; P. O'Hearn, J. Reynolds, H. Yang, *Local Reasoning about Programs that Alter Data Structures*, CSL 2001; C. Calcagno, P. O'Hearn, H. Yang, *Local Action and Abstract Separation Logic*, LICS 2007 | Separation logic, iterated separating conjunction, local actions, and the frame rule |
| G. Tan, A. W. Appel, *A Compositional Logic for Control Flow*, VMCAI 2006 | Multi-entry/multi-exit open code fragments and linking rules |
| G. Wood, [*Ethereum: A Secure Decentralised Generalised Transaction Ledger*](https://ethereum.github.io/yellowpaper/paper.pdf), Yellow Paper, Shanghai edition `efc5f9a`, 2025-02-04 | §9.4.3 on valid jump destinations, Appendices G–H on gas and instructions. Shanghai is the minimum fork for the emitted subset because Appendix H.2 includes `PUSH0` at `0x5f` ([EIP-3855](https://eips.ethereum.org/EIPS/eip-3855)). |
| V. Buterin, [*Contract Code Size Limit*](https://eips.ethereum.org/EIPS/eip-170), Ethereum Improvement Proposals, EIP-170, 2016 | 24,576-byte contract code limit |
| V. Buterin and M. Swende, [*Gas Cost Increases for State Access Opcodes*](https://eips.ethereum.org/EIPS/eip-2929), Ethereum Improvement Proposals, EIP-2929, 2020 | Cold and warm storage access costs for `SLOAD` and `SSTORE` |
| V. Buterin and C. Reitwiessner, [*New opcode STATICCALL*](https://eips.ethereum.org/EIPS/eip-214), Ethereum Improvement Proposals, EIP-214, 2017 | Static execution and forbidden state changes |
| W. Tang, [*Structured Definitions for Net Gas Metering*](https://eips.ethereum.org/EIPS/eip-2200), Ethereum Improvement Proposals, EIP-2200, 2019 | Storage write gas checks and refund accounting |

## Source file provenance (SHA-256)

The repository does not distribute these PDF files. Each row identifies the
exact file version to which section and page citations refer:

| Source | File | SHA-256 |
| --- | --- | --- |
| [Schuster et al., extended report, 2025](https://pl.cs.uni-tuebingen.de/publications/schuster25compiling.pdf) | PDF | `d7e86cfd4afd9f673fd4317ed9950a06b4d2376fa7f3fd1d9d3a84d27ff6635e` |
| [Lawrence, UCAM-CL-TR-705, 2007](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf) | PDF | `94342fb7e365ef9fcb46093026bbf175a5c5d72dafe9fc32474c9272239f86a6` |
| [Rouvoet–Krebbers–Visser, POPL 2021 preprint](https://doi.org/10.1145/3434303) | PDF | `e26bce5633d42748bb1fc65716c62833baf47179ae5e1e1f73d41cdf5f90fc01` |
| Rouvoet, TU Delft PhD Dissertation, Oct. 2021 (`ISBN 978-94-6384-256-3`) | PDF | `843c9ca2c9063dd5568a7048441bde909b69e3af2705962324496eb6385905c7` |
| [Kondyrev–Spivak, arXiv:2509.05462v2, 2026](https://arxiv.org/abs/2509.05462v2) | PDF | `4a0aa6a89a2232ae58251d78ab2aa13179ea8eb8b2351a09be5bea2e9905d07e` |
| [Román–Sobociński, LMCS 21(2), 2025](https://doi.org/10.46298/LMCS-21(2:9)2025) | PDF | `8d34da8f010f438e5ff0d0791a3dc338204c55d08ee591a4a18287d193902711` |
| [Aberlé, arXiv:2604.01303v1, 2026](https://arxiv.org/abs/2604.01303v1) | PDF | `141104295f3e3ce4602e55c6166cc7fb1e2e59ff94f5fb1687b2d366da23485c` |
| [McBride, MSFP 2018, arXiv:1807.04085v1](https://arxiv.org/abs/1807.04085v1) | PDF | `1f16e47ea8a8b14e199dc4b396854b708eb17097ac6dfc238e8af29db718b827` |
| [Ghalayini–Krishnaswami, *The denotational semantics of SSA*, arXiv:2411.09347v2, 2024](https://arxiv.org/abs/2411.09347v2) | PDF | `d04c46f9b4e5084414c003acfdb86f7c2506787e026d9df1685722c603c5143e` |

## Additional reference files (SHA-256)

Related published works recorded as background references:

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
| [Bonchi–Cioffo–Di Giorgio–Di Lavore, *Tape diagrams for monoidal monads*, arXiv:2503.22819, 2025](https://arxiv.org/abs/2503.22819) | `76f1f158afc51fd8135c72da463f5dac3b5dbc6cf8392878bfcc178a890df9a0` |
| [Bonchi–Di Giorgio–Di Lavore, *A diagrammatic basis for computer programming*, arXiv:2512.07240, 2025](https://arxiv.org/abs/2512.07240) | `e9adf578697d87b09fc0b7339b0e0fd6f95fe304d7efbb197383d20aa868f319` |
