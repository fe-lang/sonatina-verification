# From binding witnesses to wiring

A label interface says which entries a fragment offers and which jumps still need destinations. A term records how its children bind those occurrences. The compiler reads the same binding forward to route control and backward to supply jump addresses or continuation obligations. Lean checks the split representation, [reassociation of open interfaces](#generalization) and its [verification](#verification-of-an-open-rotation). The general interpretation is a proposed specification.

## The smallest distinguishing example

A fragment makes one jump \(j\) of type \(\psi\). Its neighbour exports two entries \(a\) and \(b\) of type \(\psi\). Keep both entries visible to the parent. The interfaces admit two witnesses for exactly the same judgment

$$
(\varnothing,[\psi])\mathbin{\bullet}([\psi,\psi],\varnothing)
  \simeq ([\psi,\psi],\varnothing).
$$

Fix the order of the exposed entries. One witness sends \(j\) to \(a\), the other to \(b\). With entries returning 0 and 1 respectively, execution from the jump distinguishes the witnesses. All three interfaces are identical across the two experiments. In particular, a decision procedure that returns only success has thrown away executable information.

Here \(j,a,b\) name **occurrences** for exposition. An occurrence is a position in a finite typed family. Two positions can have the same type. Renumbering positions must transport the references to them. There is no global namespace.

For a closed test use two jump occurrences \(j_0,j_1\) selected by a branch and two entries \(a,b\). Bind both imports and hide both exports. Keep the ordinary entrance and return visible.

| Binding | Input 0 | Input 1 |
| --- | --- | --- |
| \(j_0\mapsto a,\ j_1\mapsto b\) | 0 | 1 |
| \(j_0\mapsto b,\ j_1\mapsto a\) | 1 | 0 |

The second binding is well typed. A caller observing the returned word refutes the redirect. Swapping the implementations at the same time restores both answers. This gives separate tests for binding validity, execution and a sound transformation.

## One binary join

**Source construction.** Arjen Rouvoet, Robbert Krebbers and Eelco Visser, [*Intrinsically Typed Compilation with Nameless Labels*](https://ajrouvoet.github.io/files/popl-21-preprint.pdf#page=14), Proc. ACM Program. Lang. 5 (POPL), Article 22, 2021, §§3.1–3.3, give a proof-relevant composition of interfaces \(K=(E,I)\) of exports and imports. In each direction, `Binds` splits imports disjointly into bound and remaining occurrences. Matching bound occurrences against exports allows overlap with the remaining exports, so a used entry can be re-exported. Finally the remaining exports combine disjointly and remaining imports can overlap. The bag permutations and the two separation relations are explicit in A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, §§5.4–5.5, pp. 131–136.

**Checked representation.** [Split](../../Sonatina/Binding/Split.lean#L21) specializes the list relation in Rouvoet’s Figure 4.7 to disjoint and overlapping splits. Only the latter has a `both` constructor. [BagSplit](../../Sonatina/Binding/Split.lean#L90) adds the three permutations of Figure 5.9. Sonatina represents each permutation by [mutually inverse functions on typed occurrences](../../Prelude/Indexed.lean#L273). We compare the action on occurrences and make no claim of recovering a particular permutation derivation. [Binds and Comp](../../Sonatina/Binding/Interface.lean#L35) implement the premises of Figure 5.10. Writing \(\uplus\) for disjoint separation and \(\cup\) for overlapping separation gives

$$
\mathrm{Binds}(E,I,E',I') =
\sum_{\Delta} (I' \uplus \Delta \simeq I) \times (E' \cup \Delta \simeq E).
$$

[Comp.left, right and expose](../../Sonatina/Binding/Interface.lean#L91) read off the following three functions. Lean checks [injection and coverage for individual bag splits](../../Sonatina/Binding/Embedding.lean#L160). The full correspondence with the alternative occurrence representation remains open.

**Proposed occurrence representation.** Write \(K_L=(E_L,I_L)\) and \(K_R=(E_R,I_R)\) for the children and \(K=(E,I)\) for the parent. Use a finite occurrence set with a payload type at each position for every context. A candidate representation of a witness \(w:K_L\mathbin{\bullet}K_R\simeq K\) consists of three type-preserving injections

$$
\begin{aligned}
v &: E   \hookrightarrow E_L+E_R,\\
l &: I_L \hookrightarrow E_R+I,\\
r &: I_R \hookrightarrow E_L+I.
\end{aligned}
$$

Embed the three codomains in \(T=E_L+E_R+I\) by their tags. Require that the images **jointly cover** \(T\). In a constructive implementation each target can carry a selected preimage, or a finite check can derive coverage. Store the choices in `Type`. Derive all other views from one representation.

| Constraint | Consequence |
| --- | --- |
| \(v\) is injective | Each exposed entry comes from a particular child. No inner binder is exported twice. |
| \(l\) and \(r\) are total and select one summand | An import binds across the join or survives outside. A bound import cannot also remain open. |
| Each of \(l,r\) is injective separately | Two imports from opposite children may share an outer import. Distinct imports of one child cannot be merged at this join. |
| Every inner export is covered | An unused binder must remain visible. A used binder can be hidden or retained. |
| Every outer import is covered | Every outstanding obligation has at least one actual use. |

The combined map need not be injective. A used entry can receive control both from an exposed outer entry and from an internal jump. Many callers can reach one entry through a tree of such binary joins.

**Proposed correspondence at the level of occurrences.** From a split derivation, follow each outer export through the disjoint export merge. Follow each child import through its bound or residual summand. The permutations select the actual occurrences. Conversely, partition \(I_L\) by the tag of \(l\). Its \(E_R\) part gives the bound occurrences. Those occurrences and the right-hand image of \(v\) jointly cover \(E_R\), with overlap recording re-export. Apply the symmetric construction to \(r\). The two residual import images cover \(I\), with overlap recording contraction. This gives a way to reconstruct splits up to the enumeration of intermediate families. The round trip to prove is equality of routes on occurrences after reindexing. Different derivations can carry different intermediate permutations.

Keep this local witness **at the join**. A table of final destinations alone loses the tree of intermediate interfaces and the points at which callers were combined. A [finite comparison](../notes/binding-correspondence.md) tests the proposed correspondence for small interfaces.

## Where the witness lives in the IR

The [direct cut](../../Sonatina/Sequent/Syntax.lean#L154) derives both the argument table and the binding when messages pass unchanged to matching clauses. In general, field selection and destination can vary independently. A clause expecting one word can receive either field of a pair while its destination stays fixed. Conversely, two clauses can take the same arguments and compute different results. The [checked exchange](sequents.md#a-distinguishing-client) varies each choice.

For a closed cut, **one table suffices to execute the transfer**. [Transfer.wireDelivers](../../Sonatina/Sequent/Interface.lean#L165) proves that composing argument selection and binding into a single `Wire` preserves every delivered message. The table need not recover the chosen factorization. With two identical signatures, swapping the intermediate imports and swapping them back at binding delivers the same messages as two identity maps. An open cut must also account for public entries that a producer never selects.

[Code.cut and Code.seq](../../Sonatina/Sequent/Syntax.lean#L55) each store a binding witness and evidence for that particular connection. At a cut, the preparation table chooses an import and its arguments. Several producer outcomes may choose the same import. The witness then sends each declared import to a clause or an outer import. In a sequence the witness connects the two children's label interfaces. The [interface PRSA](../../Sonatina/Binding/Algebra.lean#L60) uses `Comp` as separation. The split of the children's static resources is independent.

[Code.view](../../Sonatina/Sequent/Projection.lean#L198) derives the binding tree from the term. Its leaves mark jumps, entries or empty interfaces. The code and its proofs stay in the term. At a cut, [Code.routeView and Code.enterView](../../Sonatina/Sequent/Projection.lean#L257) show that decoding the tree destination with the prepared or incoming fields gives the exact operational transfer, including a possible escape.

In the [open sequence check](../../Sonatina/Checks/OpenSequent.lean#L173), ordinary fallthrough runs an increment. A jump that escapes the first child enters the second after that increment. [The projected route](../../Sonatina/Checks/OpenSequent.lean#L202) reaches the same clause as the second public entry. This distinction explains why the binding tree alone cannot execute the program.

## Interpreting the witness

Use the [wiring convention](../../ARCHITECTURE.md#open-diagrams-and-their-interpretation) of Grigory Kondyrev and David I. Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/pdf/2509.05462v2#page=19), arXiv:2509.05462v2, 2026, §§3.2–3.3. Give each payload type \(\psi\) a polynomial \(p_\psi\). Write \([S]=\sum_{s\in S}p_{\psi_s}\). In the simplest case \(p_\psi(X)=X^{D_\psi}\), where \(D_\psi\) indexes data slots. For heterogeneous slots one can use the multivariate version in Remark 3.5.

An export is a way **into** a fragment. An import is a way **out**. On label ports alone put \(B(K)=([E],[I])\). After tagging the targets and reordering sums, the three maps give a single routing

$$
\rho_w:E+I_L+I_R\longrightarrow I+E_L+E_R.
$$

Interpret each source occurrence by sending its entire summand to the destination summand selected by \(\rho_w\). This gives

$$
\Phi_w:[E]+[I_L]+[I_R]\longrightarrow [I]+[E_L]+[E_R]+1,
$$

hence a loose map \(B(K_L)+B(K_R)\to B(K)\) in \(\mathrm{Int}(\mathrm{Poly}_\star)\), or equivalently a binary operation of its wiring operad. The final \(1\) is the partiality summand. These label connections never select it. An unresolved jump is routed to an outer import, and successful return needs its own port.

For a monomial payload the map of positions is \(\rho_w\). The map of directions at \(s\) has type \(D_{\psi_{\rho_w(s)}}\to D_{\psi_s}\). It is identity after transporting along payload agreement. At a carrier \(X\) the wire sends \((s,x)\) to \((\rho_w(s),x)\) with that transport understood. If multiple positions share a destination, only the active transfer passes its data. Any branch inspecting the data or adapter computing a new value must be supplied by a box. The [existing `Sharing.routing`](../../Sonatina/Analysis/Sharing.lean) implements the common-payload polynomial map for a supplied function. [Dispatch through typed occurrences](#evidence-at-the-shared-entry) checks a composition of total wires for the case below. General operadic composition remains open.

**Ordinary control is additional structure.** A fragment with entry \(\sigma\) and fallthrough \(\tau\) has box

$$
B(\sigma,\tau;K)=\left(p_\sigma+[E],\ p_\tau+[I]\right).
$$

Omit absent ports. The sequential constructor wires the outer entry to the first entry, the first fallthrough to the second entry, and the second fallthrough to the outer fallthrough, where present and type compatible. A return can instead go to an explicit outer return port. A commutative operation on label interfaces alone cannot specify sequential order.

In the closed example take empty jump payloads, with one control position and no slots per occurrence. The branch has box \((y,1+1)\), the two-entry body has box \((1+1,y)\), and the outer box is \((y,y)\). At a carrier containing words 0 and 1 the branch implementation selects \(j_0\) or \(j_1\) on those inputs. The wire sends the selected tag to \(a\) or \(b\). The body returns its corresponding constant. Both unit summands represent successful transfers with no data. Their tags distinguish them from the extra partiality summand.

## Reading the same witness backward

Fix an assignment \(\eta\) of typed destinations to inner exports and outer imports. Each source occurrence \(s\) gets its destination by precomposition

$$
(\rho_w^*\eta)(s)=\eta(\rho_w(s)).
$$

For assembly, supply addresses for the two children's exports from their layouts and for outstanding imports from the environment. Restrict the result to \(I_L\) and \(I_R\) to fill both jump environments, and to \(E\) to report the composite's exports. This is the role of the witness in [Rouvoet, Krebbers and Visser, §§3.3 and 7](https://ajrouvoet.github.io/files/popl-21-preprint.pdf#page=15). The [backend](../../ARCHITECTURE.md#intrinsically-typed-co-contextual-bytecode) must still prove that the chosen addresses are valid and encodable.

For verification, a required entry contract at a destination induces an obligation at every incoming occurrence. Conversely, to specify one body for several callers, group their assumptions by the fibre of \(\rho_w\). For target \(t\), input \(x\) and assumptions \(P_s\) indexed by incoming occurrences, the grouped precondition is

$$
\sum_{s:\rho_w^{-1}(t)} P_s(x).
$$

The postcondition can use the particular caller and admission witness. The executable body sees only the payload that arrives. This is the [sharing rule](../../ARCHITECTURE.md#combining-obligations). A caller tag in a proof gives the body no extra runtime bit and no permission to duplicate the caller's resources.

At a [hole](../../ARCHITECTURE.md#dependent-separation-at-the-hole), `Fits` can express the requirements of this specific join. The dependent wand quantifies over admissible extensions and can mention their particular witness in its conclusion. Reusing a fixed witness keeps its routes. Changing the witness requires comparing the reassembled programs. Taking a fibre of a routing, transporting an address and pulling tests back through execution are three distinct operations.

## What composition must preserve

Consider two callers \(A,B\) with one import each and a provider \(C\) with one export \(c\). Both callers should reach \(c\) and the whole should expose no labels.

| Parenthesization | Inner join | Outer join |
| --- | --- | --- |
| \((A\mathbin{\bullet}B)\mathbin{\bullet}C\) | Contract the imports into a shared requirement | Bind it to \(c\) and hide \(c\) |
| \(A\mathbin{\bullet}(B\mathbin{\bullet}C)\) | Bind \(B\) to \(c\) and keep \(c\) visible | Bind \(A\) to \(c\) and hide \(c\) |

### Contraction and re-export

**Checked construction.** Allow \(A,B\) to import arbitrary lists \(U,V\) and export nothing. Let \(C\) offer \(Z\) and import nothing. The root has no label ports. Given [two actual composition witnesses](../../Sonatina/Binding/Contraction.lean#L71) on the left, [reassociate](../../Sonatina/Binding/Reassociate.lean#L133) builds both witnesses on the right. Its other input is a typed permutation \(q:U\cong X\) choosing the numbering of the new exports. Identity suffices.

1. Recover \(o:U\cup V\simeq D\) from the first join and \(p:D\cong Z\) from the second. The first join has no exports to bind. The second leaves no imports or exports. [Residual and matched](../../Sonatina/Binding/Reassociate.lean#L71) extract the surviving permutations in these two situations. Even a bag split with an empty side may reorder every occurrence.
2. [Change the endpoints of the same overlap](../../Sonatina/Binding/Contraction.lean#L120) to obtain \(o':X\cup V\simeq Z\). In \(B\bullet C\) use \(o'\) as the export premise of \(\mathrm{Binds}(Z,V,X,\varnothing)\) with \(\Delta=V\). Its left-only entries remain visible, right-only entries are used and hidden, and shared entries are used and re-exported.
3. Bind \(U\) to \(X\) by \(q\) and hide all of \(X\). The two uses of \(q\) cancel on the route out of \(A\).

Write \(o_L,o_R\) for the inclusions read from the split. For the original and reassociated routings \(f,g:U+V\to Z\), [preserves](../../Sonatina/Binding/Reassociate.lean#L137) supplies the pointwise comparison \(e_i:f(i)=g(i)\).

| Original site | Contract first | Re-export first |
| --- | --- | --- |
| \(a\) in \(A\) | \(p(o_L(a))\) | \(p(o_L(q^{-1}(q(a))))\) |
| \(b\) in \(B\) | \(p(o_R(b))\) | \(p(o_R(b))\) |

**Where the square lives.** The intermediate boxes \((0,[D])\) and \(([X],0)\) have opposite polarities. In the singleton case no polarity-preserving permutation identifies them. Instead compare the two composites with the original leaves and root fixed. With the input and output sums of the loose map written out, both route \([U]+[V]\) to \([Z]\). This exposes the destination of each jump even though the root has no label ports. [SameRoute.address](../../Sonatina/Binding/Contraction.lean#L93) permits any common typed address assignment. [SameRoute.runs](../../Sonatina/Binding/Contraction.lean#L100) gives an isomorphism of runs for any body relation at the selected signature.

### Evidence at the shared entry

[Protocol.wire](../../Sonatina/Binding/Dispatch.lean#L39) implements a total lens at each initial resource. An issue carries a payload, a site of its signature and a split with the caller's frame. The wire changes only the site. A reply carries the response and an actual resumption split. Both travel back unchanged. [The three path equations](../../Sonatina/Binding/Dispatch.lean#L96) factor the lens through the two joins on the left and through each caller’s path on the right. [SameRoute.square](../../Sonatina/Binding/Dispatch.lean#L117) proves the resulting [positive polynomial comparison](../notes/reindexing.md#which-cell-of-int) with identity sides. The resource algebra of the call is independent of the label composition proofs.

Use the dependent specification of C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1, 2026, §5.1, Definition 5.1. Fix a caller specification \(H\). Suppressing the payload and splits, the [grouped contract](../../Sonatina/Binding/Dispatch.lean#L45) at the provider is

$$
\begin{aligned}
G_0(z) &= \sum_i (f(i)=z)\times H_0(i),\\
G_1(z,(i,\alpha,h),d) &= H_1(i,h,d).
\end{aligned}
$$

Keep this one contract fixed across the change. The left admission is \((i,\mathrm{refl},h)\) and the right admission is \((i,e_i,h)\). Both return the provider's postcondition evidence for the original caller. [SameRoute.above](../../Sonatina/Binding/Dispatch.lean#L122) compares these independently defined lifts. Path induction on \(e_i\) identifies the transported admission and every decoded reply. The path used in the verification is exactly the one used in the wiring. For a different fixed provider specification, [reroute](../../Sonatina/Checks/Universes.lean#L156) transports a supplied lift and the caller's dependent separating implication.

[The check](../../Sonatina/Checks/Binding.lean#L33) uses two entries of identical signature, hidden permutations and an exclusive cell in the frame. \(A_0\) and \(B_1\) both resume with 41 and return 50 after adding the retained 9. Their proof obligations require different evidence types. [verifiedRun](../../Sonatina/Checks/Binding.lean#L111) compares the resumed resource, answer and evidence together for every site. Omitting \(q\) at the outer join sends \(A_0\) to the other entry and yields 49. [noLift](../../Sonatina/Checks/Binding.lean#L121) rules out **any** lift for that redirect under the same two specifications.

### Generalization

**Checked for arbitrary finite label interfaces.** Let \(w:\mathrm{Comp}(A,B,M)\) and \(t:\mathrm{Comp}(M,C,Z)\). Each fragment may import and export. Given only \(w,t\), [Comp.reassociate](../../Sonatina/Binding/Wiring.lean#L129) computes a term of type

$$
\sum_{N:\mathrm{Interface}}
\sum_{p:\mathrm{Comp}(A,N,Z)}
\sum_{q:\mathrm{Comp}(B,C,N)}
\prod_{\psi}\prod_{s:S_\psi}
\rho_{w,t}(s)=\rho_{p,q}(s).
$$

Here \(S=I_A+I_B+I_C+E_Z\) and destinations are \(D=E_A+E_B+E_C+I_Z\), each indexed by signature \(\psi\). These are the source and target sums of the label wiring with the leaves and root fixed. [Before and after](../../Sonatina/Binding/Wiring.lean#L79) follow the two trees independently through `Comp.left`, `right` and `expose`. [Interface.assocPreserves](../../Sonatina/Binding/Algebra.lean#L80) identifies the comparison for the witnesses returned by the separation logic itself.

**Construction.** A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, §5.5, Figures 5.11–5.14, derives associativity abstractly for a pair of separation relations with cross-split laws. Sonatina specializes the construction to typed bags and carries a destination for each occurrence through the derivation.

1. [Assign destinations](../../Sonatina/Binding/Boundary.lean#L67). Tag the four summands of \(D\). The export map of \(M\) is determined by \(A,B\). Its import map is determined by \(C,Z\). Thus the two maps can be computed independently even when the program jumps in both directions. Each context embeds in \(D\). Distinct contexts may share an image.
2. [Cross-split](../../Sonatina/Binding/Cross.lean#L78). Given \(a\cup b\simeq z\) and \(c\uplus d\simeq z\), form the four intersections of the row images \(a,b\) and column images \(c,d\). Each row splits disjointly and each column permits overlap. Apply this to the exports of \(M\) and again to its imports with the roles of the two joins exchanged.
3. [Reassociate the twelve premises](../../Sonatina/Binding/Rotation.lean#L49). A bound context \(\Delta\) occurs in both diagrams. Splitting it on the import side supplies a decomposition needed on the export side and conversely. Reassociate the three leaf contexts and root in each diagram.
4. [Apply inverse cross-split](../../Sonatina/Binding/Cross.lean#L95). In the representation by fixed destinations the two column images must be disjoint. For the exports they lie in \(E_B\) and \(E_C\). For the imports they lie in \(I_Z\) and \(E_A\). The original tags establish both facts without a premise on the caller.
5. [Rebuild the witnesses](../../Sonatina/Binding/Boundary.lean#L98). Enumerate fresh internal contexts in destination order. [Merge.realize](../../Sonatina/Binding/Realize.lean#L65) constructs an ordered split and typed permutations back to each required numbering. Its evidence states that either inclusion preserves the assigned destination. [Rotation.preserves](../../Sonatina/Binding/Wiring.lean#L101) follows the paths in both trees to that common destination. No decision procedure for equality of signatures is required.

### Verification of an open rotation

The [square](../../Sonatina/Binding/Wiring.lean#L149) and [displayed comparison](../../Sonatina/Binding/Wiring.lean#L154) specialize the [shared entry rule](#evidence-at-the-shared-entry) to the full source family \(S\). The proof compares the total polynomial maps after writing out the two polarities. It covers one interaction with its reply. For independent specifications \(U,V\), [transport](../../Sonatina/Binding/Wiring.lean#L163) sends an existing lift \(h\) over the original wiring to

$$
\sum_{h':\mathrm{Lift}(\rho_{p,q},U,V)}
\mathrm{Above}(e,h,h').
$$

[moveCaller](../../Sonatina/Checks/Universes.lean#L182) applies this result to a dependent separating implication. Label binding and ownership of the caller's frame use separate algebras.

**Distinguishing example.** [Three open fragments](../../Sonatina/Checks/OpenBinding.lean#L21) each export one entry and have three imports of the same signature. One root import remains open. \(A\) is hidden and \(B,C\) are public. The [eleven checked routes](../../Sonatina/Checks/OpenBinding.lean#L51) are

| Source | Destinations in occurrence order |
| --- | --- |
| Jumps of \(A\) | \(B,C\), outside |
| Jumps of \(B\) | \(A,C\), outside |
| Jumps of \(C\) | \(B,A\), outside |
| Public entries | \(B,C\) |

The new \(B\bullet C\) interface offers \(B,C\) and requires \(A\) and the outside destination. [verified](../../Sonatina/Checks/OpenBinding.lean#L96) compares the resumed resource, result and proof with an exclusive cell in the frame. [Swapping the public entries](../../Sonatina/Checks/OpenBinding.lean#L112) preserves every jump but changes the first public answer from 8 to 9. The same contract admits no lift for this swap.

### Remaining obligations

The [substitution rule](substitution.md) lifts a rotation through arbitrary binding trees and transports dependent verification for one dispatch. Uniqueness of derivations, the pentagon law for verification transports, semantics of repeated visits and validation of encoded addresses remain open. A predicate inspecting the intermediate tree itself requires an additional transport law. The implementation scans the destination list to enumerate each new region. It retains computational witnesses in `Type`. Measure construction and repeated routing costs before choosing a storage format for large functions.

The [proposed cut algorithm](../notes/binding-reassociation.md) collects all distinct destinations outside the cut reached by imports inside it. These are its residual imports. Expose each binder inside the cut that is referenced from outside or remains externally visible. Preserve the maps between these occurrences and the original ones. This construction proposes a new factorization. It cannot recover the source tree from a final routing.

**Proposed laws, in dependency order**

1. **Resolution.** Prove the split and occurrence presentations agree on every selected destination and payload transport. Instantiating destination assignments with the identities of the targets themselves detects a wrong redirect even when target code happens to behave identically.
2. **Substitution.** [Context.plugEval](substitution.md#interpreting-a-refill) proves compatibility with nesting for total label routing. Connect this interpretation to operadic substitution with ordinary control ports and payload maps. Show that the reindexings compose coherently. A [PRSA](../../Prelude/Separation.lean) supplies new split witnesses. Its associativity field alone makes no assertion about their routing.
3. **Execution.** Relate [Code.eval](../../Sonatina/Sequent/Syntax.lean#L89) to the wiring algebra for an entire composite. For an execution algebra \(\mathcal A\), ordinary control connections \(o\) and admission \(\pi\), prove

   $$
   \mathrm{run}(\mathrm{join}(o,w,d_L,d_R,\pi)) =
   \mathcal A(\mathrm{wire}_o(w))(\mathrm{run}(d_L),\mathrm{run}(d_R)).
   $$

   For structural reassociation, seek a [displayed action on runs](../notes/displayed-execution.md) over the route agreement in step 2. Finite deterministic routing admits an action on body runs and a [lift to verification evidence](verification.md). The case of arbitrary trees of binding witnesses still requires a correspondence with the wiring algebra.
4. **Transformation.** A consistent permutation of destination ports gives a candidate [double-category cell](https://arxiv.org/pdf/2509.05462v2#page=27) with the corresponding reindexing on the boundary. In the branch example the routing changes from \(\rho\) to \(\sigma\circ\rho\) and the body from \(h\) to \(h\circ\sigma^{-1}\). Cancellation proves the same answer. With fixed identity legs, Theorem 4.1 requires equal loose maps. Distinct wirings that only agree after interpretation require a separate [contextual comparison](../../ARCHITECTURE.md#contextual-equivalence).
