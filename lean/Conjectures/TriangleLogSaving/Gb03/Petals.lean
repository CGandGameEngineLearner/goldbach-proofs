import Conjectures.TriangleLogSaving.Gb03.Plenty
import Conjectures.TriangleLogSaving.Gb03.Board

-- Adapted from our GL05.
-- Adapted from our GQ03 with original credits.
namespace TideB
open Finset Filter Real
open scoped Classical
noncomputable section

def unit (h r : ℕ) : V := ![(h:ℤ)+10200*r,r]
def rowOK (M : ℕ) (v : V) (r : ℕ) (i : Fin 9) (x : ℕ) : Prop :=
  ∀ j ∈ offs i, center M v ((x:ℤ)+j*r) ∧
    ((x:ℤ)+j*r) % 5 = (if i=4 then 4 else 1) ∧
    if h : i.val < 4 then ∀ a ∈ gain ⟨i.val,h⟩, ((x:ℤ)+j*r+a*R v).toNat.Prime
    else ∀ d ∈ arms v, ((x:ℤ)+j*r+d).toNat.Prime

private def aa : Finset ℤ := {0,1,-1,10,-10,1000,-1000,1200,-1200}
private def pp : Finset ℤ := {10100,9900,-9900,-10100}
private def ww : Finset ℤ := {100,-100}
private def need (i : Fin 9) := if h : i.val < 4 then gain ⟨i.val,h⟩ else aa
private def leftP (i : Fin 9) := (offs i).biUnion fun j =>
  (pp ∪ need i).image fun b => j+10100+b
private def rightP (i : Fin 9) := (offs i).biUnion fun j => ww.image fun b => 100-j-b
private def roughP (i : Fin 9) := (offs i).biUnion fun j =>
  (aa \ need i).image fun b => j+10100+b
private def avoidP (i : Fin 9) := (offs i).biUnion fun j =>
  (ww.image fun b => 100-j+20000-b) ∪ (aa.image fun b => 100-j+10000-b)

private lemma config (i : Fin 9) :
    leftP i ⊆ window 40000 ∧ rightP i ⊆ window 40000 ∧ roughP i ⊆ window 40000 ∧
    avoidP i ⊆ window 40000 ∧ 0 ∈ leftP i ∧ 0 ∈ rightP i ∧
    Disjoint (leftP i) (roughP i) ∧ Disjoint (avoidP i) (rightP i) ∧
    (leftP i).card + (rightP i).card ≤ (if i.val < 4 then 8 else 60) ∧
    (roughP i).card ≤ if i.val < 4 then 7 else 0 := by
  have hs : ∀ j ∈ offs i, 0 ≤ j ∧ j ≤ 2400 := by fin_cases i <;> decide
  have hn : ∀ b ∈ pp ∪ need i, -10100 ≤ b ∧ b ≤ 10100 := by fin_cases i <;> decide
  have ha : ∀ b ∈ aa, -1200 ≤ b ∧ b ≤ 1200 := by decide
  have hw : ∀ b ∈ ww, -100 ≤ b ∧ b ≤ 100 := by decide
  have hz : (0:ℤ) ∈ offs i := by fin_cases i <;> decide
  have hr (x : ℤ) (hx : x ∈ rightP i) : -2400 ≤ x ∧ x ≤ 200 := by
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have := hw b hb
    have := hs j hj
    omega
  have hu (x : ℤ) (hx : x ∈ avoidP i) : 200 < x ∧ x ≤ 30000 := by
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    have := hs j hj
    rcases mem_union.mp h with h|h
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have := hw b hb
      omega
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have := ha b hb
      omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have := hs j hj
    have := hn b hb
    exact mem_Icc.mpr (by omega)
  · intro x hx
    have := hr x hx
    exact mem_Icc.mpr (by omega)
  · intro x hx
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have := hs j hj
    have := ha b (mem_sdiff.mp hb).1
    exact mem_Icc.mpr (by omega)
  · intro x hx
    have := hu x hx
    exact mem_Icc.mpr (by omega)
  · exact mem_biUnion.mpr ⟨0,hz,mem_image.mpr ⟨-10100,mem_union_left _ (by decide),by decide⟩⟩
  · exact mem_biUnion.mpr ⟨0,hz,mem_image.mpr ⟨100,by decide,by decide⟩⟩
  · fin_cases i <;> decide +kernel
  · exact disjoint_left.mpr fun x hx hy => not_lt_of_ge (hr x hy).2 (hu x hx).1
  · have h : (offs i).card * (pp ∪ need i).card + (offs i).card * ww.card ≤
        if i.val < 4 then 8 else 60 := by fin_cases i <;> decide
    refine le_trans (Nat.add_le_add (card_biUnion_le.trans ?_) (card_biUnion_le.trans ?_)) h
    all_goals rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun _ _ => card_image_le
  · have h : (offs i).card * (aa \ need i).card ≤
        if i.val < 4 then 7 else 0 := by fin_cases i <;> decide
    refine card_biUnion_le.trans (le_trans ?_ h)
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ _ => card_image_le

private lemma armCode {h r : ℕ} {d : ℤ} (hd : d ∈ arms (unit h r)) :
    ∃ b ∈ aa, d = b*r := by
  have pos (i : Fin 5) : ∃ b : ℤ, b ∈ aa ∧ -b ∈ aa ∧ D (unit h r) i = b*r := by
    fin_cases i
    · exact ⟨0,by decide,by decide,by simp [D]⟩
    · exact ⟨1,by decide,by decide,by simp [D,R,unit]⟩
    · exact ⟨10,by decide,by decide,rfl⟩
    · exact ⟨1000,by decide,by decide,rfl⟩
    · exact ⟨1200,by decide,by decide,rfl⟩
  rcases mem_union.mp hd with hd|hd
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨b,hb,_,he⟩ := pos i
    exact ⟨b,hb,he⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨b,_,hb,he⟩ := pos i
    exact ⟨-b,hb,by rw [he,neg_mul]⟩

private lemma primeRough {p M : ℕ} (hp : p.Prime) (hm : 2000 ≤ M) (hl : M ≤ 4*p) :
    √(log (23*M:ℝ)) < log p.minFac := by
  rw [hp.minFac_eq]
  have ht : (500:ℝ) ≤ p := by exact_mod_cast (by omega : 500 ≤ p)
  have hu : (M:ℝ) ≤ 4*p := by exact_mod_cast hl
  have h : 2 < log p := by
    rw [Real.lt_log_iff_exp_lt (by positivity), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hs := Real.log_le_log (show (0:ℝ) < 23*M by positivity)
    (show (23:ℝ)*M ≤ (p:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hs
  norm_num at hs
  exact Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)

private lemma convertRow {M h r x : ℕ} {i : Fin 9} (hm : 2000 ≤ M) (hc : chart 40000 M h r)
    (hx : viable 40000 M h r (decide (i = 4)) (leftP i) (rightP i) (roughP i) (avoidP i) x) :
    rowOK M (unit h r) r i (x+10100*r) := by
  obtain ⟨hmh,hh,_,hr,_,hd⟩ := hc
  obtain ⟨hx,hu,he,hp,hq,hj,ht⟩ := hx
  intro j hjs
  have hs : ∀ j ∈ offs i, 0 ≤ j ∧ j ≤ 2400 := by fin_cases i <;> decide
  obtain ⟨jl,ju⟩ := hs j hjs
  have jp := mul_nonneg jl (Int.natCast_nonneg r)
  have jq := mul_le_mul_of_nonneg_right ju (Int.natCast_nonneg r)
  have pr (b : ℤ) (hb : b ∈ pp ∪ need i) :
      ((x:ℤ)+10100*r+j*r+b*r).toNat.Prime := by
    have h1 := hp (j+10100+b) (mem_biUnion.mpr ⟨j,hjs,mem_image.mpr ⟨b,hb,rfl⟩⟩)
    convert h1 using 2
    ring
  refine ⟨?_,?_,?_⟩
  · unfold center
    push_cast
    rw [show H (unit h r) = (h:ℤ)+10200*r from rfl, show S (unit h r) = 10000*(r:ℤ) from rfl]
    refine ⟨⟨by omega, by omega⟩,?_,?_,?_⟩
    · intro b hb
      have hcode : ∃ a ∈ ww, b = a*r := by
        simp only [wings,mem_insert,mem_singleton] at hb
        rcases hb with rfl|rfl
        · exact ⟨100,by decide,rfl⟩
        · exact ⟨-100,by decide,by rw [neg_mul]; rfl⟩
      obtain ⟨a,ha,rfl⟩ := hcode
      constructor
      · convert hq (100-j-a) (mem_biUnion.mpr ⟨j,hjs,mem_image.mpr ⟨a,ha,rfl⟩⟩) using 2
        ring
      · convert hj (100-j+20000-a) (mem_biUnion.mpr ⟨j,hjs,mem_union_left _
          (mem_image.mpr ⟨a,ha,rfl⟩)⟩) using 3
        ring
    · intro b hb
      simp only [ports,mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl|rfl|rfl
      · convert pr 10100 (mem_union_left _ (by decide)) using 2
        simp [S,B,R,unit]; ring
      · convert pr 9900 (mem_union_left _ (by decide)) using 2
        simp [S,B,R,unit]; ring
      · convert pr (-9900) (mem_union_left _ (by decide)) using 2
        simp [S,B,R,unit]; ring
      · convert pr (-10100) (mem_union_left _ (by decide)) using 2
        simp [S,B,R,unit]; ring
    · intro d hd'
      obtain ⟨b,hb,rfl⟩ := armCode hd'
      constructor
      · convert hj (100-j+10000-b) (mem_biUnion.mpr ⟨j,hjs,mem_union_right _
          (mem_image.mpr ⟨b,hb,rfl⟩)⟩) using 3
        ring
      · have le : (((h:ℤ)+10200*r+10000*r).toNat:ℝ) ≤ 23*M := by
          exact_mod_cast (show ((h:ℤ)+10200*r+10000*r).toNat ≤ 23*M by omega)
        refine lt_of_le_of_lt (Real.sqrt_le_sqrt (Real.log_le_log
          (by exact_mod_cast (show 0 < ((h:ℤ)+10200*r+10000*r).toNat by omega)) le)) ?_
        by_cases hn : b ∈ need i
        · have bl := mul_le_mul_of_nonneg_right
            ((show ∀ a ∈ aa, -1200 ≤ a by decide) b hb) (Int.natCast_nonneg r)
          exact primeRough (pr b (mem_union_right _ hn)) hm (by omega)
        convert ht (j+10100+b) (mem_biUnion.mpr ⟨j,hjs,
          mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,hn⟩,rfl⟩⟩) using 1
        rw [show (x:ℤ)+10100*r+j*r+b*r = x+(j+10100+b)*r by ring]
  · have h5 : (5:ℤ) ∣ (r:ℤ) := by exact_mod_cast dvd_trans (by decide : 5 ∣ 10) hd
    push_cast
    rw [Int.add_emod, Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h5 j),
        Int.add_emod (x:ℤ), Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h5 10100)]
    simpa using he
  · push_cast
    split
    · rename_i hi
      intro a ha
      exact pr a (mem_union_right _ (by simpa [need,hi] using ha))
    · rename_i hi
      intro d hd'
      obtain ⟨b,hb,rfl⟩ := armCode hd'
      exact pr b (mem_union_right _ (by simpa [need,hi] using hb))

theorem petals :
   ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℕ, ∃ M h r : ℕ, M₀ ≤ M ∧ chart 40000 M h r ∧
     ∀ i : Fin 9, ∃ T : Finset ℕ,
       (∀ x ∈ T, rowOK M (unit h r) r i x) ∧
       c*M ≤ T.card * (log M)^(if i.val < 4 then (8:ℕ) else 60) *
         (√(log M))^(if i.val < 4 then (7:ℕ) else 0) := by
  obtain ⟨c,hc,hp⟩ := plenty 40000 (by decide)
  refine ⟨c,hc,?_⟩
  intro M₀
  obtain ⟨M,h,r,hM,ha,hp⟩ := hp (max 2000 M₀)
  refine ⟨M,h,r,(le_max_right _ _).trans hM,ha,?_⟩
  intro i
  obtain ⟨hl,hr,ht',hj,h0,h1,hdis',hdis,hsize,hrough⟩ := config i
  obtain ⟨T,ht,hc'⟩ := hp (decide (i=4)) _ _ _ _ hl hr ht' hj h0 h1 hdis' hdis
  refine ⟨T.image (· + 10100*r),?_,hc'.trans ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact convertRow ((le_max_left _ _).trans hM) ha (ht x hx)
  rw [card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)]
  have hlog : 1 ≤ log M := by
    rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast (by omega : 0 < M))]
    exact Real.exp_one_lt_d9.le.trans (by
      have hM' : (2000:ℝ) ≤ M := by exact_mod_cast (by omega : 2000 ≤ M)
      linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hsize) (by positivity))
    (pow_le_pow_right₀ (Real.one_le_sqrt.mpr hlog) hrough) (by positivity) (by positivity)

end
end TideB
