import Conjectures.Goldbach.PoleLong.PolePacking
import Conjectures.Goldbach.PoleLong.PrimeBits

/-! An effective estimate for the off-diagonal Abel mean on the actual samples.
The spacing constant is explicit, and is too costly for the TH-8002 scale. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Jacobi

theorem point_upper {r t x : ℝ} (hr : 1/2 ≤ r) (hu : r < 1)
    (hx : 0 ≤ x) (ht : x ≤ |Real.sin t|) :
    point r t ≤ (1-r)/2 + weight (1-r) x := by
  have hd := den_pos (show 0 ≤ r by linarith) hu t
  have he : 0 < 1-r := sub_pos.mpr hu
  have hh : (1-r+x)^2 ≤ 2*((1-r)^2 + 4*r*Real.sin t^2) := by
    have h : x^2 ≤ Real.sin t^2 :=
      (pow_le_pow_left₀ hx ht 2).trans_eq (sq_abs _)
    nlinarith only [sq_nonneg (1-r-x),h,sq_nonneg (Real.sin t),
      mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.sin t))]
  have hl : lens r t ≤ weight (1-r) x := by
    rw [lens,weight,div_le_div_iff₀ hd (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (1-r))]
  have hn : 0 ≤ lens r t := by unfold lens; positivity
  rw [point]
  linarith only [hl,mul_le_mul_of_nonneg_right hu.le hn]

theorem scaled_upper {r B : ℝ} (hr : 1/2 ≤ r) (hu : r < 1) (hb : 0 < B)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    kernel r (angle p) (angle q) ≤
      (1-r)/2 + weight (B*(1-r)) |B*(value q^2-value p^2)| := by
  let x := |value q^2-value p^2|
  have hx : 0 ≤ x := abs_nonneg _
  have he : x = |Real.sin (angle p-angle q)| * |Real.sin (angle p+angle q)| := by
    rw [← abs_mul,sin_prod,cos_value hp,cos_value hq]
  have h₁ : x ≤ |Real.sin (angle p-angle q)| := by
    rw [he]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h₂ : x ≤ |Real.sin (angle p+angle q)| := by
    rw [he]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hs : weight (B*(1-r)) (B*x) = weight (1-r) x := by
    rw [weight,weight,← mul_add,mul_pow,mul_pow]
    ring_nf
    field_simp
  rw [abs_mul,abs_of_pos hb,kernel]
  change _ ≤ (1-r)/2 + weight (B*(1-r)) (B*x)
  rw [hs]
  linarith only [point_upper hr hu hx h₁,point_upper hr hu hx h₂]

theorem packed {S : Finset ℕ} {r B : ℝ} (hr : 1/2 ≤ r) (hu : r < 1) (hb : 0 < B)
    (hp : ∀ i ∈ S, Nat.Prime i)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ B*|value i^2-value j^2|) :
    off S r ≤ (1-r)/2 * (S.card:ℝ)^2 + 4*B*(1-r)*S.card := by
  let w := B*(1-r)
  have hw : 0 < w := mul_pos hb (sub_pos.mpr hu)
  calc
    _ ≤ ∑ _p ∈ S, ((S.card:ℝ)*((1-r)/2) + 4*w) := by
      refine sum_le_sum fun p hsp => ?_
      let f (q : ℕ) := B*(value q^2-value p^2)
      have hsep : ∀ i ∈ S.erase p, ∀ j ∈ S.erase p, i ≠ j → 1 ≤ |f i - f j| := by
        intro i hi j hj h
        rw [show f i-f j = B*(value i^2-value j^2) by unfold f; ring,abs_mul,abs_of_pos hb]
        exact hs i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 h
      have hpos : ∀ i ∈ S.erase p, 1 ≤ |f i| := by
        intro i hi
        rw [show f i = B*(value i^2-value p^2) from rfl,abs_mul,abs_of_pos hb]
        exact hs i (mem_erase.mp hi).2 p hsp (mem_erase.mp hi).1
      rw [← sum_erase_add _ _ hsp,ite_eq_left (show p=p from rfl),add_zero]
      calc
        _ ≤ ∑ q ∈ S.erase p, ((1-r)/2 + weight w |f q|) := by
          refine sum_le_sum fun q hq => ?_
          rw [ite_eq_right (Ne.symm (mem_erase.mp hq).1)]
          exact scaled_upper hr hu hb (hp _ hsp) (hp _ (mem_erase.mp hq).2)
        _ ≤ _ := by
          rw [sum_add_distrib,sum_const,nsmul_eq_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (card_le_card (erase_subset p S))) (by linarith))
            (both_sides hw f _ hsep hpos)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold w; ring

theorem spacing {n i j : ℕ} (hi : i ∈ pool n) (hj : j ∈ pool n) (hne : i ≠ j) :
    1 ≤ 4*(n:ℝ)^22*|value i^2-value j^2| := by
  obtain ⟨hpi,hil,_⟩ := pool_mem hi
  obtain ⟨hpj,hjl,_⟩ := pool_mem hj
  have h : 0 < (cross i j:ℝ) := by
    have hi' := hpi.pos
    have hj' := hpj.pos
    have hd := (pool_proper n).diff hi hj hne
    rw [cross_eq hi' hj']
    positivity
  have hz : 1 ≤ (cross i j:ℝ) := by
    exact_mod_cast (show 1 ≤ cross i j from Nat.cast_pos.mp h)
  rw [cross_eq hpi.pos hpj.pos] at hz
  calc
    _ ≤ _ := hz
    _ ≤ 4*(n:ℝ)^11*n^11*|value i^2-value j^2| := by gcongr
    _ = _ := by ring

theorem effective {n : ℕ} (hn : 0 < n) {a : Fin 30} (ha : a.val.Coprime 30)
    {r : ℝ} (hr : 1/2 ≤ r) (hu : r < 1) :
    let N := ((samples n a).card:ℝ)
    off (samples n a) r ≤ (1-r)/2*N^2 + 16*(n:ℝ)^22*(1-r)*N := by
  have h := packed hr hu (by positivity : 0 < 4*(n:ℝ)^22) (sample_proper (Y:=n) ha).1
    (fun _ hi _ hj => spacing (sample_subset ha hi) (sample_subset ha hj))
  dsimp only
  linarith only [h]

end HeckeShadow.Pole
