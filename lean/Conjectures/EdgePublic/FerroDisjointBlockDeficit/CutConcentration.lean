import Conjectures.EdgePublic.FerroDisjointBlockDeficit.CutMean

noncomputable section
namespace FTOD.EndWindow

open Finset Equiv Filter
open scoped Classical

variable {r l : ℕ} {β : ℝ}

variable {a b p t δ : ℝ} {k : ℕ}

lemma tally_blend (B : Finset (X l)) (a b : ℝ) (k : ℕ) (σ : Perm (X l)) :
    tally (blend B a (a+b)) k σ = a * cnt univ k σ + b * cnt B k σ := by
  have hs : cnt B k σ = ∑ z : X l,
      if z ∈ B then (if Alive σ z k then (1 : ℝ) else 0) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  rw [hs,cnt,mul_sum,mul_sum,← sum_add_distrib,tally]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ B <;> by_cases he : Alive σ z k <;> simp [blend,he,hz]

lemma tmean_local_exp (hb : 0 < β) (a b : ℝ) (k : ℕ) (B : Finset (X l)) :
    tmean β a k (fun σ => Real.exp (-b * cnt B k σ)) =
      Zval β k (blend B a (a+b)) / lap l β a k := by
  rw [tmean_av hb,Zval_eq]
  refine congrArg (fun y => av l β y / lap l β a k) (funext fun σ => ?_)
  rw [bias,← Real.exp_add,tally_blend,neg_add,neg_mul,neg_mul]

lemma tmean_mgf (hr : r ≤ l) (hb : 0 < β) (ha : 0 ≤ a) (ha' : a ≤ b) (k : ℕ) :
    tmean β a k (fun σ => Real.exp (-b * cnt (boxSites r l) k σ)) ≤
      Real.exp (loss β (2*b) k r + a * V r) * lap r β b k := by
  have hc := ha.trans ha'
  have hm : |a| ≤ 2*b := by rw [abs_of_nonneg ha]; linarith
  have hn : |a+b| ≤ 2*b := by rw [abs_of_nonneg (by positivity)]; linarith
  have h := patch_local (a:=a) (b:=a+b) hr hb (show 0 ≤ 2*b by positivity) k
    (blend (boxSites r l) a (a+b)) (fun _ => a) (blend_bound _ hm hn) (fun _ => hm)
    (fun _ hz => ite_eq_left hz) (fun _ _ => rfl) (fun _ hz => ite_eq_right hz)
  have hh : lap r β (a+b) k ≤ lap r β b k := by
    rw [lap_av r β (a+b) k,lap_av r β b k]
    refine av_mono hb fun σ => Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (cnt_nonneg _ _ σ)
  have hx : 1 ≤ Real.exp (a * V r) * lap r β a k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lap_min r hb ha k) (Real.exp_pos _).le)
    rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]
  rw [tmean_local_exp hb,div_le_iff₀ (lap_pos l hb a k)]
  apply le_of_mul_le_mul_right _ (lap_pos r hb a k)
  refine h.trans ?_
  change Real.exp (loss β (2*b) k r) * (lap l β a k * lap r β (a+b) k) ≤ _
  have hh' := hh.trans (le_mul_of_one_le_right (lap_pos r hb b k).le hx)
  rw [Real.exp_add]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh' (lap_pos l hb a k).le) (Real.exp_pos _).le).trans_eq (by ring)

lemma centered_mgf (hr : r ≤ l) (hb : 0 < β) (ha : 0 < a) (ha' : a ≤ b)
    (hδ : a ≤ b*δ) (hs : loss β (2*b) k r ≤ b*δ * V r)
    (hd : lap r β b k ≤ Real.exp (-b * (p-δ) * V r)) :
    tmean β a k (fun σ => Real.exp (b * (p-3*δ) * V r - b * cnt (boxSites r l) k σ)) ≤ 1 := by
  simp only [sub_eq_add_neg, Real.exp_add,← neg_mul]
  rw [tmean_mul]
  refine (mul_le_mul_of_nonneg_left (tmean_mgf hr hb ha.le ha' k) (Real.exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [hs,mul_le_mul_of_nonneg_right hδ (volume_pos r).le]

lemma abs_upper (hδ : 0 < δ) (hb : 0 < b) (hv : 1 ≤ b*δ * V r) (p y : ℝ) :
    |y/(V r:ℝ)-p| ≤ y/(V r:ℝ)-p + 6*δ +
      (2*δ)*Real.exp (b * (p-3*δ) * V r - b * y) := by
  let u := b * (p-3*δ) * V r - b * y
  have he : 0 < Real.exp u := Real.exp_pos _
  have hw : 0 < b * (V r:ℝ) := mul_pos hb (volume_pos r)
  have hl : p - 3*δ - y/(V r:ℝ) ≤ δ * Real.exp u := by
    apply le_of_mul_le_mul_left _ hw
    have h : b * (V r:ℝ) * (p - 3*δ - y/(V r:ℝ)) = u := by
      have hv' := (volume_pos r).ne'
      dsimp [u]
      field_simp
    rw [h]
    have hu : u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
    exact hu.trans ((le_mul_of_one_le_left he.le hv).trans_eq (by ring))
  rw [abs_le]
  change -(y / (V r:ℝ) - p + 6*δ + 2*δ*Real.exp u) ≤ _ ∧ _ ≤ _ + 2*δ*Real.exp u
  constructor <;> linarith only [hl, hδ, mul_pos hδ he]

lemma mean_abs (hr : r+3 ∣ l+3) (hb : 0 < β) (ha : 0 < a) (hb' : 0 < b)
    (ha' : a ≤ b) (hδ : 0 < δ) (had : a ≤ b*δ)
    (hs : loss β (2*b) k r ≤ b*δ * V r) (hv : 1 ≤ b*δ * V r)
    (hd : lap r β b k ≤ Real.exp (-b * (p-δ) * V r))
    (he : Real.exp (-a * (p+δ) * (V l:ℝ)) ≤ lap l β a k) :
    tmean β a k (fun σ => |cnt (boxSites r l) k σ / (V r:ℝ) - p|) ≤ 9*δ := by
  have hl := tmean_box hb ha hr he
  have hle : r ≤ l := Nat.le_of_add_le_add_right (Nat.le_of_dvd (by omega) hr)
  have hc := centered_mgf hle hb ha ha' had hs hd
  refine (tmean_mono hb a k
    (fun σ => abs_upper hδ hb' hv p (cnt (boxSites r l) k σ))).trans ?_
  rw [tmean_add,tmean_add,tmean_sub,tmean_const l hb,tmean_const l hb,tmean_mul]
  linarith only [hl,mul_le_mul_of_nonneg_left hc hδ.le]

theorem tilted_concentrates (hb : 0 < β) (k : ℕ) :
    Concentrates β k (floorRate β k) := by
  intro ε he
  let δ := ε/9
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨b,hb',hd⟩ := above_lap hb (sub_lt_self (floorRate β k) hδ)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hd.and (surface_small β (2*b) k (mul_pos hb' hδ)))
  refine ⟨R,min b (b*δ),lt_min hb' (mul_pos hb' hδ),?_⟩
  intro r hr a ha hsmall N
  obtain ⟨hs,hv,hw⟩ := hR r hr
  obtain ⟨l,hl,hdiv,hpow⟩ := select_volume hb ha (lt_add_of_pos_right (floorRate β k) hδ) r N
  refine ⟨l,hl,hdiv,?_⟩
  exact (mean_abs hdiv hb ha hb' ((lt_min_iff.mp hsmall).1.le) hδ
    ((lt_min_iff.mp hsmall).2.le) hv hw hs hpow).trans_eq (by unfold δ; ring)

end FTOD.EndWindow
end
