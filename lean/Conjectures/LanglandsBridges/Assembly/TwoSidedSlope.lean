import Conjectures.LanglandsBridges.Assembly.SeedCount

namespace LiuEisenstein.RowBudget
open Matrix
variable {G I V : Type} [Group G] {F : V → Type} [∀ v, Field (F v)] {m : ℕ}

/-- Use the actual eigenrow of Q to obtain the required factorization,
then apply the seed comparison to every supported choice of lift. -/
theorem supportTwoSided (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (R : ∀ v, G →* Matrix (Fin m) (Fin m) (F v))
    (poles : ∀ g, ∃ E : V →₀ ℕ, ∀ v j k, -(E v : ℤ) ≤ ν v (R v g j k))
    (δ : I → G) (g₀ : G) (i₀ : I) (L : I → V →₀ ℤ)
    (Q K : Subgroup G) (E : V →₀ ℕ) (o : Fin m)
    (atSeed : ∀ i v, MinAt (ν v) (R v (δ i * g₀) o) (L i v))
    (compact : ∀ u ∈ K, ∀ v i j, -(E v : ℤ) ≤ ν v (R v u i j))
    (W : Q →* Multiplicative ℤ)
    (line : ∀ p : Q, ∀ v j, j ≠ o → R v p.val o j = 0)
    (deg : ∀ p : Q, ∃ D : V →₀ ℤ, (∀ v, ν v (R v p.val o o) = D v) ∧ (W p).toAdd = -total D)
    (p₀ : Q) (seed : p₀.val⁻¹ * (δ i₀ * g₀) ∈ K)
    (gap : ∀ i, i ≠ i₀ → 4 * (cost E : ℤ) ≤ total (L i₀) - total (L i)) :
    let h := fun i => (total (L i₀) - total (L i)).toNat
    ∃ loss err : G → ℕ, loss g₀ = 0 ∧ ∀ g i (p : Q), p.val⁻¹ * (δ i * g) ∈ K →
      (h i : ℝ) / 2 - loss g ≤ ((W p).toAdd : ℝ) - (W p₀).toAdd ∧
      ((W p).toAdd : ℝ) - (W p₀).toAdd ≤ (h i : ℝ) + err g := by
  classical
  intro h
  have triv := degreeTrivial ν laws R Q K E o compact W line deg
  obtain ⟨d,hd⟩ := supportedDegree Q K δ W triv
  let supp := fun g i => ∃ p : Q, p.val⁻¹ * (δ i * g) ∈ K
  let w := fun i v => R v (δ i) o
  have move (i v g) : w i v ᵥ* R v g = R v (δ i * g) o := by
    rw [map_mul]; rfl
  have start (i v) : MinAt (ν v) (w i v ᵥ* R v g₀) (L i v) := by rw [move]; exact atSeed i v
  have prod (p : Q) (v : V) (u : G) (j : Fin m) :
      R v (p.val * u) o j = R v p.val o o * R v u o j := by
    rw [map_mul, Matrix.mul_apply]
    exact Finset.sum_eq_single_of_mem o (Finset.mem_univ _) fun k _ hk => by rw [line p v k hk,zero_mul]
  have nz (p : Q) (v : V) : R v p.val o o ≠ 0 := by
    have he := prod p v p.val⁻¹ o
    rw [mul_inv_cancel,map_one,one_apply_eq] at he
    exact left_ne_zero_of_mul (he.symm.trans_ne one_ne_zero)
  have fact : ∀ g i, supp g i → ∃ (u : G) (c : ∀ v, F v) (D : V →₀ ℤ), u ∈ K ∧
      (∀ v, c v ≠ 0) ∧ (∀ v, ν v (c v) = D v) ∧ d g i = -total D ∧
      ∀ v j, (w i v ᵥ* R v g) j = c v * R v u o j := by
      rintro g i ⟨p,hp⟩
      obtain ⟨D,hD,eq⟩ := deg p
      refine ⟨_,fun v => R v p.val o o,D,hp,nz p,hD,(hd g i p hp).trans eq,?_⟩
      intro v j
      rw [move]
      simpa only [mul_inv_cancel_left] using prod p v (p.val⁻¹ * (δ i * g)) j
  obtain ⟨loss,hzero,lower⟩ := uniformChamberSlope ν laws R poles w g₀ i₀ L start K E o compact d supp
    ⟨p₀,seed⟩ fact gap
  choose B M hM _ htotal _ using moveRows ν laws R poles w g₀ L start
  have close (g i) (hi : supp g i) : |d g i + total (M g i)| ≤ cost E := by
    obtain ⟨u,c,D,hu,hc,hD,hW,f⟩ := fact g i hi
    rw [hW,add_comm,← sub_eq_add_neg]
    exact compactFactor ν laws c hc D (M g i) E hD (fun v => w i v ᵥ* R v g) o
      (fun v => R v u) (fun v => R v u⁻¹) (fun v => by rw [← map_mul,mul_inv_cancel,map_one])
      (fun v j l => ⟨compact u hu v j l,compact _ (K.inv_mem hu) v j l⟩) f (hM g i)
  refine ⟨loss,fun g => cost (B g) + cost (B g₀) + 2 * cost E,hzero,?_⟩
  intro g i p hp
  rw [← hd g i p hp,← hd g₀ i₀ p₀ seed]
  refine ⟨lower g i ⟨p,hp⟩,?_⟩
  have c₀ := abs_le.mp (close g₀ i₀ ⟨p₀,seed⟩)
  have c := abs_le.mp (close g i ⟨p,hp⟩)
  have t := abs_le.mp (htotal g i)
  have t₀ := abs_le.mp (htotal g₀ i₀)
  have ub : d g i - d g₀ i₀ ≤ (h i : ℤ) + ((cost (B g) + cost (B g₀) + 2 * cost E : ℕ) : ℤ) := by
    unfold h; omega
  exact_mod_cast ub

#print axioms supportTwoSided
end LiuEisenstein.RowBudget
