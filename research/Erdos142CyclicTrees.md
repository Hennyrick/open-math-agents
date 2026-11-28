# Single replacements in cyclic ternary constructions

Let G_m be the integers modulo 3^m. A ternary tree of depth m starts from the single residue in G_0. At each level, choose any two of the three lifts of every retained residue. The choices may depend on the residue. Its leaf set T in G_m has 2^m elements. All arithmetic progressions below have three terms and nonzero difference.

**Theorem.** Suppose m ≥ 1 and delete any v in T. There is exactly one point outside the original T that can be added to the remaining set without creating a progression. It is the unchosen lift of v modulo 3^(m−1). In particular, deleting one point and adding any number of new points cannot increase the size of T.

This contrasts with the integer interval of length 3^m, where one well-chosen deletion from the usual ternary construction permits m additions. The cyclic case matters because a progression-free residue alphabet can be used repeatedly in positional constructions. See the [previous interval result](Erdos142ParityNotes.md).

## Proof

Every tree is progression-free. Project a hypothetical progression to the preceding level. By induction its three projections coincide, so it would have to occupy all three lifts of a single residue. Only two were retained. This also proves that replacing v by its unchosen sibling works.

Two small facts control the converse.

1. **Lifting with two available choices.** Suppose three distinct projected residues form a progression. Fix any representative of one of them. If two lifts are available above each of the other two, some choice completes a progression above. In the relation x−2y+z=0, varying the two lifts changes the carry by the sum of two two-element subsets of the integers modulo 3. Every coefficient involved is nonzero modulo 3, and such a sum contains all three residues. The projected terms are distinct, so the lifted progression is nontrivial.
2. **Four points modulo nine.** A progression-free subset of the integers modulo 9 cannot have two points in one class modulo 3 and at least one in each other class. Translate the doubled class to the pair 0, 3. Its remaining representatives are 1+3i and 2+3j with i,j in {0,1,2}. Each of the nine choices contains a progression. Both finite facts are verified in [the Lean source](Erdos142CyclicFibres.lean).

Induct on m. For m=1 there are three points on the circle and the assertion follows directly. For the induction step let P be the projection of T, and e the projection of v. Assume y outside T could be added after deleting v. If its projection is in P, it must be e: every other occupied fibre already has two points and adding a third makes a progression.

It remains to rule out a projection w outside P. If the projected set obtained from P by replacing e with w contains a progression, it uses w and two members of P other than e. Both of those fibres still have two lifts. Fact 1 gives a progression using y, which is impossible. Thus that projected replacement is progression-free. The induction hypothesis puts w in the same three-point fibre as e at the preceding level. Write u for the other retained member of that fibre. The preimage in G_m of the triple e,u,w is a coset of the subgroup of order nine. Identify this coset with the integers modulo 9 by translation and division by the step 3^(m−2). The three fibres over e,u,w contain at least one, two and one retained points respectively. Fact 2 excludes precisely this situation. This completes the induction.

In the graph of *all* progression-free sets of size 2^m, with edges for single-point replacements, the component of a tree consists exactly of the trees with the same penultimate level P. Each of its 2^(m−1) fibres independently chooses one of three omitted digits. A replacement changes just one of these choices, and every such change is possible. Hence this component has 3^(2^(m−1)) vertices.

## A larger explicit set at depth ten

On the circle of size 59,049 = 3^10 every such tree has 1,024 points. The following construction gives 1,060.

Take the ten residues D = {0,2,7,8,10,15,19,21,24,25}, which are progression-free modulo 37. Let H be Gavin Theobald's 106-point set of span 795, translated to start at zero. Use every integer 37a+d with a in H and d in D. These integers are distinct by division with remainder. The largest is 29,403, so two such integers have sum less than 59,049. A progression on the circle would therefore be an ordinary integer progression. Reducing it modulo 37 forces all three low digits to agree, leaving an ordinary progression in H. The Lean file contains both alphabets. The 106-point entry is credited to Theobald in [Wróblewski's database](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT).

At every greater depth, retaining two lifts above each point of this larger set preserves progression-freeness. More strongly, write m=10j+s with 0≤s<10. Use the 1,060-point set in each of j consecutive ten-digit blocks and a tree in the remaining s positions. In any cyclic progression, reduction modulo the lowest block forces its three digits to coincide. Subtract that common digit and divide by the block modulus. Repeating proves that all three full residues coincide. Thus the unrestricted cyclic optimum is at least 1,060^j × 2^s. Its ratio to the tree size is at least (1,060/1,024)^j, which grows without bound. The same sets, with their least nonnegative representatives, are progression-free in the integer interval. This comparison exhibits an exponential gap in the ternary digit length from the entire single-replacement component. The resulting lower bound on the unrestricted extremal function is weaker than Behrend's classical bound. The unrestricted order of growth in Erdős #142 remains open.

The induction above is a written proof. The Lean file verifies the two finite ingredients, the concrete witness and the general positional product lemma. The independent [exhaustive checker](CyclicTreeCheck.py) tests every single-deletion neighbourhood of all 3, 27 and 2,187 trees at depths one, two and three respectively.

