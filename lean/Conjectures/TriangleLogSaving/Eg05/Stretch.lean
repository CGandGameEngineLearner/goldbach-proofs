import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseConcatMulti
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen

open Finset Conjectures.Goldbach.Ogp07.Peluse
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def sym (H : ℕ) := Icc (-(H:ℤ)) H

lemma sym_ne {H : ℕ} : (sym H).Nonempty := ⟨0,mem_Icc.mpr (by omega)⟩
lemma sym_card (H : ℕ) : (sym H).card = 2*H+1 := by rw [sym,Int.card_Icc]; omega

lemma mean_pow {ι : Type} {S : Finset ι} (hs : S.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) (e : ℕ) :
    (𝔼 i ∈ S, f i)^e ≤ 𝔼 i ∈ S, f i^e := by
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have h := (convexOn_pow (𝕜 := ℝ) e).map_sum_le (p:=f) (t:=S)
    (w:=fun _ => (S.card:ℝ)⁻¹) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']) hf
  simpa only [smul_eq_mul,← mul_sum,expect_eq_sum_div_card,div_eq_inv_mul] using h

def normBox {s : ℕ} (N L : ℕ) (a : Fin s → ℤ) (f : ℤ → ℂ) : ℝ :=
  (N:ℝ)⁻¹ * boxPowR (fun j => (DirWeight.unifSymm L).scale (a j)) f

lemma normBox_nonneg {s N L : ℕ} (hs : 1 ≤ s) (a : Fin s → ℤ) {f : ℤ → ℂ}
    (hf : SuppBounded N f) : 0 ≤ normBox N L a f := by
  obtain ⟨_,B,_,hb⟩ := hf
  exact mul_nonneg (by positivity) (boxPowR_nonneg hs _ hb)

lemma plain {N : ℕ} {f : ℤ → ℂ} (hf : SuppTriple N 4 f) : SuppBounded N f := by
  obtain ⟨h,B,hB,_,hg⟩ := hf
  exact ⟨h,B,hB,hg⟩

lemma concat_cost {H K d : ℕ} {a x : ℝ} (hk : 80 ≤ K) (hh : K^4 ≤ H) (hd : d ≤ K)
    (ha : 0 ≤ a) (ha' : a ≤ K) (hx : 0 ≤ x) :
    a * ((80 * ((K^4:ℕ):ℝ) * ((K^4:ℕ):ℝ)) ^ (2*d) * x +
      (d:ℝ)*(1/((K^4:ℕ):ℝ)+1/(H:ℝ)+8/((K^4:ℕ):ℝ))) ≤
        (K:ℝ)^(9*(2*d)+1) * x + (K:ℝ)⁻¹ := by
  have hk' : 80 ≤ (K:ℝ) := by exact_mod_cast hk
  have kp : 0 < (K:ℝ) := by linarith
  have hl : 1/(H:ℝ) ≤ 1/((K^4:ℕ):ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hh)
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul ha' (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) (show 80*((K^4:ℕ):ℝ)*((K^4:ℕ):ℝ) ≤ (K:ℝ)^9 from ?_) _)
        hx) (by positivity) (by positivity)).trans_eq ?_
    · push_cast
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk'
        (by positivity : 0 ≤ (K:ℝ)^4)) (by positivity : 0 ≤ (K:ℝ)^4)).trans_eq (by ring)
    · rw [← pow_mul,pow_succ']; ring
  · refine (mul_le_mul ha' (mul_le_mul (show (d:ℝ) ≤ K by exact_mod_cast hd)
      (add_le_add_left (add_le_add_right hl _) _) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
    push_cast
    field_simp
    linarith

def Stretch (s d e a T : ℕ) (j : Fin d → Fin s) :=
  ∀ {N H L K : ℕ}, 1 ≤ N → T ≤ K → K^4 ≤ H → 2*H ≤ L →
  ∀ (u v : Fin s → ℤ) {f : ℤ → ℂ}, SuppTriple N 4 f →
    (𝔼 x ∈ sym H, normBox N L (fun i => u i*x+v i) f)^e ≤
      (K:ℝ)^a * normBox N (6*H*L) (u ∘ j) f + (K:ℝ)⁻¹

lemma append_void {α : Type} {s : ℕ} (a : Fin s → α) (b : Fin 0 → α) :
    Fin.append a b = a := by
  have hb : b = Fin.elim0 := funext fun i => i.elim0
  rw [hb, Fin.append_elim0] <;> rfl

theorem stretch (s : ℕ) (hs : 2 ≤ s) :
    ∃ d e a T : ℕ, ∃ j : Fin d → Fin s,
      s ≤ d ∧ 1 ≤ e ∧ 80 ≤ T ∧ Stretch s d e a T j := by
  obtain ⟨d,q,e,c,j,u,_,hd,_,he,h⟩ := affine_concat_step s 0 hs
  have hq : q = 0 := by
    by_contra hn
    exact (u ⟨0,Nat.pos_of_ne_zero hn⟩).elim0
  subst q
  obtain ⟨t,ht⟩ := exists_nat_gt ((4:ℝ)^c)
  refine ⟨d,e,9*(2*d)+1,80+d+t,j,hd,he,by omega,?_⟩
  intro N H L K hn hk hh hl v w f hf
  have hk' : 1 ≤ K := by omega
  have hp : 1 ≤ K^4 := one_le_pow₀ hk'
  have h0 := h hn (hp.trans hh) hp hp (show (1:ℝ) ≤ 4 by norm_num)
    (fun _ => L) (fun _ => hl) v w Fin.elim0 hf
  simp only [append_void] at h0
  rw [expect_eq_sum_div_card, sym_card, div_eq_inv_mul]
  exact h0.trans (concat_cost (by omega) hh (by omega) (by positivity)
    (ht.le.trans (by exact_mod_cast (show t ≤ K by omega)))
    (normBox_nonneg (s:=d) (by omega) (v ∘ j) (plain hf)))

end EG05.Uniform
end
