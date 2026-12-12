# A sharp short-window companion to E05 / E05 的最优短窗口补充

**Proposed research note, not an assigned task.** The [existing E05 lemma](../../../lean/Conjectures/Goldbach/Rfc11CmParameterLocalDensity.lean) concerns 15 units-pair hits per 105 odd parameters. Here we control a partial block and distinguish pairs modulo swapping. We do not replace the E05 target or obtain primality.

## Statement and proof

For natural p,q with q ≥ 65 let i be a hit when both p+2i and q−2i are coprime to 105. Among i=0,…,32 at least three hits are congruent modulo 3. In particular these contain two different unordered pairs. The length 33 is best possible for either goal.

Modulo 3 at most two classes are excluded, so keep one class i=r+3j, with r=0,1,2 and j=0,…,10. Modulo 5 and 7 the slopes ±6 are units, so each modulus excludes at most two j-classes. Modulo 5 at most five slots are removed and modulo 7 at most four. Nine distinct deletions would require both maxima without overlap. To remove five mod 5, the excluded classes must include 0, covering 0,5,10. To remove four mod 7, the classes must be chosen from 0,1,2,3; to avoid 0 and 10 they must be 1 and 2. Their positions 1,8,2,9 meet all nonzero classes mod 5, forcing an overlap with the second mod-5 class. Hence at least three positions remain. Each unordered pair occurs at most twice because the left entry is strictly increasing.

For p=115,q=177 the first 32 positions have hits 14 and 17 only, giving (143,149) and (149,143). Position 32 gives (179,113). Note 143=11·13.

## E05 interface

Put xᵢ=2ˢ(2(a+i)+1) for natural n,s,a. E05 tests that xᵢ+104 and (n+1+105−(xᵢ mod 105)) mod 105 are coprime to 105. On a fixed class r the slopes are ±3·2^(s+1), units mod 5 and 7, and the original slopes are units mod 3. The same argument establishes the 33-position three-hit statement for the residue tests. At n=374,s=1,a=31 the first 32 positions have hits 14 and 17 only, and adding position 32 gives the third hit. To interpret these tests as positive integer pairs (xᵢ−1,n+1−xᵢ) throughout the window, also require s≥1 and x₃₂≤n.

## Dependencies, scope and reproduction

Only modular arithmetic and a finite 35×35 table are used in the standalone formalization. The next lemma for review is at least 15u+3 hits in every E05 interval of length 105u+33, by splitting it into u complete periods and a tail. These are sieve candidates, not primes. Run the included Python verifier for independent residue counts; use its --lean option with Lean and leanchecker 4.36.0 to compile and replay the three modules. This is evidence for the research note, not a change to the official E05 target or a site verdict. AI assisted the exploration and formalization.

Sources: [Local24](https://github.com/aon253286-design/Local24/tree/83e1a5afc6e2bcafe6a7a8c577c14cb608ff2bd6), [E05](../../../lean/Conjectures/Goldbach/Rfc11CmParameterLocalDensity.lean), [related one-hit proposal #6371](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6371). Please independently review the quantifiers, the positive-pair boundary and the distinction between indices and unordered pairs.
