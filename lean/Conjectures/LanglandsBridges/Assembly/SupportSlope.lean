import Conjectures.LanglandsBridges.Assembly.Core.FlagLiftPK
import Conjectures.LanglandsBridges.Assembly.InverseDirection
import Conjectures.LanglandsBridges.Assembly.HeightSlope

namespace LiuEisenstein.RowBudget
open Matrix
variable {G I V : Type} [Group G] {F : V → Type} [∀ v, Field (F v)] {m : ℕ}

/-- The character degree on supported summands is independent of the chosen
parabolic factor. No choice of a parabolic lift off support is needed. -/
theorem supportedDegree (Q K : Subgroup G) (δ : I → G) (W : Q →* Multiplicative ℤ)
    (triv : ∀ q : Q, q.val ∈ K → W q = 1) :
    ∃ d : G → I → ℤ, ∀ g i (p : Q), p.val⁻¹ * (δ i * g) ∈ K → d g i = (W p).toAdd := by
  classical
  let B := fun g i => ∃ p : Q, p.val⁻¹ * (δ i * g) ∈ K
  refine ⟨fun g i => if h : B g i then (W h.choose).toAdd else 0,?_⟩
  intro g i p hp
  have h : B g i := ⟨p,hp⟩
  simp only [dite_eq_left h]
  have hk : (h.choose⁻¹ * p : Q).val ∈ K := by
    simpa [mul_assoc] using K.mul_mem h.choose_spec (K.inv_mem hp)
  have e := triv _ hk
  rw [map_mul,map_inv,inv_mul_eq_one] at e
  rw [e]

/-- Every power remains in the same compact level. Bounded integral degrees
therefore vanish, with no separate continuity assumption on the degree. -/
theorem degreeTrivial (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (R : ∀ v, G →* Matrix (Fin m) (Fin m) (F v))
    (Q K : Subgroup G) (E : V →₀ ℕ) (o : Fin m)
    (compact : ∀ u ∈ K, ∀ v i j, -(E v : ℤ) ≤ ν v (R v u i j))
    (W : Q →* Multiplicative ℤ)
    (line : ∀ p : Q, ∀ v j, j ≠ o → R v p.val o j = 0)
    (deg : ∀ p : Q, ∃ D : V →₀ ℤ, (∀ v, ν v (R v p.val o o) = D v) ∧ (W p).toAdd = -total D) :
    ∀ q : Q, q.val ∈ K → W q = 1 := by
  intro q hq
  have bound (p : Q) (hp : p.val ∈ K) : |(W p).toAdd| ≤ cost E := by
    obtain ⟨D,hD,hw⟩ := deg p
    have eq (v : V) (j : Fin m) : (1 : Matrix (Fin m) (Fin m) (F v)) o j =
        R v p.val o o * R v p.val⁻¹ o j := by
      have h : R v p.val * R v p.val⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
      rw [← h, Matrix.mul_apply]
      exact Finset.sum_eq_single_of_mem o (Finset.mem_univ _) fun k _ hk => by rw [line p v k hk,zero_mul]
    have nz (v : V) : R v p.val o o ≠ 0 := by
      have hh := eq v o
      rw [one_apply_eq] at hh
      exact left_ne_zero_of_mul (hh.symm.trans_ne one_ne_zero)
    have idmin (v : V) : MinAt (ν v) ((1 : Matrix (Fin m) (Fin m) (F v)) o) 0 := by
      have hu := (laws v).mul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at hu
      have hh : ν v 1 = 0 := by omega
      refine ⟨⟨o,by simp,by simp [hh]⟩,?_⟩
      intro j hj
      by_cases he : o = j
      · subst j; simp [hh]
      · simp [one_apply_ne he] at hj
    have h := compactFactor ν laws _ nz D 0 E hD (fun v => (1 : Matrix (Fin m) (Fin m) (F v)) o)
      o (fun v => R v p.val⁻¹) (fun v => R v p.val) (fun v => by rw [← map_mul,inv_mul_cancel,map_one])
      (fun v i j => ⟨compact _ (K.inv_mem hp) v i j,compact _ hp v i j⟩) eq idmin
    rw [hw]
    simpa [total] using h
  have h := bound (q ^ (cost E + 1)) (K.pow_mem hq _)
  rw [map_pow] at h
  change |(cost E + 1) • (W q).toAdd| ≤ (cost E : ℤ) at h
  rw [nsmul_eq_mul, abs_mul, Nat.abs_cast] at h
  change (W q).toAdd = (0 : ℤ)
  by_contra hn
  have h1 : 1 ≤ |(W q).toAdd| := by have := abs_pos.mpr hn; omega
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((cost E + 1 : ℕ) : ℤ) by positivity)
  omega

/-- Use the actual eigenrow of Q to obtain the required factorization,
then apply the seed comparison to every supported choice of lift. -/
theorem supportSlope (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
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
    ∃ loss : G → ℕ, loss g₀ = 0 ∧ ∀ g i (p : Q), p.val⁻¹ * (δ i * g) ∈ K →
      (h i : ℝ) / 2 - loss g ≤ ((W p).toAdd : ℝ) - (W p₀).toAdd := by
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
  have step := uniformChamberSlope ν laws R poles w g₀ i₀ L start K E o compact d supp ⟨p₀,seed⟩
    (by
      rintro g i ⟨p,hp⟩
      obtain ⟨D,hD,eq⟩ := deg p
      refine ⟨_,fun v => R v p.val o o,D,hp,nz p,hD,(hd g i p hp).trans eq,?_⟩
      intro v j
      rw [move]
      simpa only [mul_inv_cancel_left] using prod p v (p.val⁻¹ * (δ i * g)) j) gap
  obtain ⟨loss,zero,est⟩ := step
  refine ⟨loss,zero,?_⟩
  intro g i p hp
  simpa only [hd g i p hp,hd g₀ i₀ p₀ seed] using est g i ⟨p,hp⟩

#print axioms degreeTrivial
#print axioms supportedDegree
#print axioms supportSlope
end LiuEisenstein.RowBudget
