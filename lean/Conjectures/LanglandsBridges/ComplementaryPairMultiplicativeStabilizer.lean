import Mathlib
import Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer.Stabilizers
import Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer.Transport

/- Jihao Liu, Global Langlands functoriality over function fields, liuxiv
   2612.0205v1, Theorem 35.11(2), pp. 1917–1921, especially p. 1920.
   https://jihaoliu.org/abs/2612.0205v1/
   The frozen statement and coordinate conventions are those of
   L-langlands-bridges-complementary-pair-multiplicative-stabilizer.
   We prove the assertions from the root matrices over Mathlib, including
   the factorization over nonreduced coefficient algebras. -/

theorem Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      let I := Fin 56
      let H := Fin 8 → ℤ
      let dot := fun x y : H => ∑ i, x i * y i
      let rt := fun x : H => dot x x = 8 ∧
        ((∀ i, Even (x i)) ∨ ((∀ i, Odd (x i)) ∧ 4 ∣ ∑ i, x i))
      let levi := fun x : H => rt x ∧ x 6 + x 7 = 0
      let top : H := ![0, 0, 0, 0, 0, 0, 2, 2]
      let d : H := ![0, 0, 0, 0, 0, -2, 2, 0]
      ∀ a : I → H, (Function.Injective a →
        (∀ x : H, (x ∈ Set.range a ↔ rt x ∧ x 6 + x 7 = 2)) →
        let M := Matrix I I k
        let R := MvPolynomial (I × I) k
        let w : I → k := fun i => if a i = d ∨ a i = top - d then (1 : k) else 0
        let X := fun (r : H) (s : k) => (1 : M) +
          Matrix.of (fun i j => if a i = a j + r then s else 0)
        let G := Submonoid.closure {g : M | ∃ r : H, levi r ∧ ∃ s : k, g = X r s}
        let coord := fun (g : M) (p : I × I) => g p.1 p.2
        let J : Ideal R := ⨅ g : ↥G, RingHom.ker (MvPolynomial.eval (coord g.val))
        let u : I → R := fun i : I => ∑ j : I,
          (MvPolynomial.X (i,j) : R) * (MvPolynomial.C (w j) : R)
        let A : Ideal R := J ⊔ Ideal.span (Set.range fun i => u i - MvPolynomial.C (w i))
        let B : Ideal R := J ⊔ Ideal.span (Set.range fun p : I × I =>
          u p.1 * MvPolynomial.C (w p.2) - u p.2 * MvPolynomial.C (w p.1))
        let tang := fun C : Ideal R => Submodule.span k {Y : M | ∀ f ∈ C,
          (∑ p : I × I, MvPolynomial.eval (coord 1) (MvPolynomial.pderiv p f) *
            coord Y p) = 0}
        B.radical = A ∧
        ringKrullDim (R ⧸ A) = (↑(78 : ENat) : WithBot ENat) ∧
        Module.finrank k ↥(tang A) = 78 ∧
        (∀ r : H, (levi r → dot r d = 4 →
          let Y : M := Matrix.diagonal (fun i => if dot r (a i) = 0 then 0 else 1)
          Y ∈ tang B ∧ Y ∉ tang A ∧ Y * Y = Y ∧
          (∀ (S : Type) [CommRing S] [Algebra k S],
            let pt := fun (C : Ideal R) (g : Matrix I I S) =>
              ∀ f ∈ C, MvPolynomial.eval₂Hom (algebraMap k S)
                (fun p : I × I => g p.1 p.2) f = 0
            let tor := fun z : S => Matrix.diagonal
              (fun i => if dot r (a i) = 0 then (1 : S) else z)
            ∀ g : Matrix I I S,
              (pt B g ↔ ∃! p : S × Matrix I I S,
                p.1 ^ 2 = 1 ∧ pt A p.2 ∧ tor p.1 * p.2 = g)))))) := by
  intro k _ _ _
  exact CPMS.reindex_result (CPMS.canonical_result k)
