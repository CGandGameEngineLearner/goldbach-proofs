import Conjectures.TriangleLogSaving.Gr05.Final
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.WideFar
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.WideAP

-- Adapted from our verified GR05 Transfer, Outer and Final. We use the
-- original Bank, Ticket, Euler estimate and residue decompositions.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace AsymG
open Crown WideAux

private lemma clear_le (A B x : ℝ) (n : ℕ) (hx : 0 < x) (hh : A*x^n ≤ B*x^n) : A ≤ B :=
  le_of_mul_le_mul_right hh (pow_pos hx n)

private theorem transferWide : ∀ᶠ N : ℕ in atTop, ∀ k, Bank N k →
    ∀ l h, N ≤ 2*l → h ≤ 15*N → ∀ (α : ℝ) (d : ℕ), 0 < d → (d:ℝ) ≤ rack N →
       Ticket N l h d α := by
  filter_upwards [abelWide,beatsWide,farWide] with N hab hbt hfar
  intro k g l h hl hh α d hd hd'
  have hr := g.rp
  have hr1 := g.l.trans g.r
  have nn := g.np
  by_cases f : Far N α
  · specialize hbt α
    specialize hfar α
    generalize Far N α = F at f hbt hfar
    refine ⟨1,0,α,(rack N)^9980,0,by decide,?_,by simp,by positivity,by simp,
      by rw [norm_zero];positivity,?_,?_⟩
    · simpa only [Nat.cast_one] using (one_le_pow₀ (n:=500) hr1)
    · intro t b ht ht'
      rw [zero_div,sub_zero]
      have hu : ((d*1*t:ℕ):ℝ) ≤ (rack N)^2 := by
        rw [mul_one,Nat.cast_mul,sq]
        exact mul_le_mul hd' ht' (by positivity) hr.le
      have hb := hbt f l h hl hh (d*1*t) b (by positivity) hu
      have hmul : (N:ℝ) ≤ (rack N)^9980*(rack N)^100 := by
        rw [← pow_add]
        exact g.full.ge.trans (pow_le_pow_right₀ hr1 (by decide))
      exact clear_le _ _ (rack N) 100 hr (hb.trans hmul)
    · intro b
      simp only [zero_div,ite_self,sub_zero,mul_one]
      have he : box l h d b = strip l h d (-(b:ℤ)) := by
        ext z
        rw [inBox,strip,mem_filter,Nat.modEq_iff_dvd,← sub_eq_add_neg,←neg_sub (b:ℤ),dvd_neg]
      rw [he]
      apply le_of_mul_le_mul_right _ (show 0 < (rack N)^20 by positivity)
      rw [← pow_add]
      exact (hfar f l h hl hh d (-(b:ℤ)) hd hd').trans g.full.ge
  unfold Far at f
  push Not at f
  obtain ⟨q,a,hq,hq',hf⟩ := f
  let β := α-(a:ℝ)/q
  have bnd : (N:ℝ)*|β| ≤ (rack N)^500 := by
    have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have he : α*q-(a:ℝ) = β*q := by dsimp [β];field_simp
    rw [he, abs_mul,abs_of_pos (by positivity : (0:ℝ) < q)] at hf
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (abs_nonneg β) h1) (Nat.cast_nonneg N)) hf
  have hm : ((d*q:ℕ):ℝ) ≤ (rack N)^501 := by
    rw [Nat.cast_mul,show (501:ℕ) = 500+1 by decide,pow_succ']
    exact mul_le_mul hd' hq' (by positivity) hr.le
  refine ⟨q,a,β,(rack N)^7000, ∑ z ∈ Icc l h, wave β z, hq,hq',
    (sub_add_cancel _ _).symm, by positivity, ?_, room_wave nn hh,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ (rack N)^7000)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hr1 (by decide)
  · intro t b ht ht'
    have hmt : ((d*q*t:ℕ):ℝ) ≤ (rack N)^505 := by
      rw [Nat.cast_mul]
      refine (mul_le_mul hm ht' (by positivity) (by positivity)).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ hr1 (by decide)
    exact (hab β bnd l h hl hh _ b (by positivity) hmt).1.trans (pow_le_pow_right₀ hr1 (by decide))
  · intro b
    exact (hab β bnd l h hl hh _ b (by positivity)
      (hm.trans (pow_le_pow_right₀ hr1 (by decide)))).2

private lemma outerNorm {N k z : ℕ} (g : Bank N k) (hz : z ≤ 15*N) (α : ℝ) :
    ‖(delta N z:ℂ)*wave α z‖ ≤ (level N)^2 := by
  have hl := g.lg
  have hp : 0 < (N:ℝ) := by exact_mod_cast g.np
  have h1 : |cash N * rough N z| ≤ level N := by
    unfold rough
    split
    · rw [mul_one,abs_of_pos g.price.1]
      exact g.price.2
    · rw [mul_zero,abs_zero]
      exact g.lp.le
  have h2 : |pw z| ≤ 2*level N := by
    unfold pw
    split
    next h =>
      have h3 : (1:ℝ) ≤ z := by exact_mod_cast h.one_le
      rw [abs_of_nonneg (log_nonneg h3)]
      have h4 := log_le_log (show (0:ℝ)<z by linarith)
        (show (z:ℝ) ≤ 15*N by exact_mod_cast hz)
      rw [log_mul (by norm_num) hp.ne'] at h4
      unfold level at *
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 15)]
    next => rw [abs_zero]; linarith
  rw [norm_mul,norm_wave,mul_one,Complex.norm_real,Real.norm_eq_abs,delta]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith

private lemma outerBudget {N k : ℕ} (g : Bank N k) :
    (((N:ℝ)/(level N)^100 + 2*(20*N*(level N)^2)/2^k)*(level N)^2 +
      rack N*(rack N)^9990) * (level N)^30 ≤ N := by
  have hl := g.lp
  have hr := g.rp
  have a : (N:ℝ)/(level N)^100*(level N)^2*(level N)^30 ≤ (N:ℝ)/3 := by
    have h : 3 ≤ (level N)^68 :=
      le_trans (by linarith only [g.lg]) (le_self_pow₀ g.l (by decide))
    calc
      _ = (N:ℝ)/(level N)^68 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) h
  have b : 2*(20*N*(level N)^2)/2^k*(level N)^2*(level N)^30 ≤ (N:ℝ)/3 := by
    have h : 120 ≤ (level N)^266 :=
      le_trans (by nlinarith only [g.lg] : 120 ≤ (level N)^2)
        (pow_le_pow_right₀ g.l (by decide))
    calc
      _ ≤ 2*(20*N*(level N)^2)/(level N)^300*(level N)^2*(level N)^30 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by positivity) g.cut) (by positivity)) (by positivity)
      _ = 40*N/(level N)^266 := by field_simp; ring
      _ ≤ 40*N/(120:ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h
      _ = _ := by ring
  have d : rack N*(rack N)^9990*(level N)^30 ≤ (N:ℝ)/3 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<3)]
    have h : (level N)^30 * 3 ≤ rack N := by
      have hh : 3 ≤ level N := by linarith only [g.lg]
      refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hl.le 30)).trans ?_
      rw [← pow_succ]
      exact (pow_le_pow_right₀ g.l (by decide)).trans g.room
    rw [mul_assoc,← pow_succ']
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by
      rw [← pow_succ]
      exact g.budget (by decide))
  simp only [add_mul]
  linarith only [a,b,d]

private theorem outerWide : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, Bank N k →
   (∀ (l h : ℕ), N ≤ 2*l → h ≤ 15*N → ∀ (α : ℝ) (d : ℕ) (b : ℤ), 0 < d → (d:ℝ) ≤ rack N → (∀ p ∈ d.primeFactors, p ≤ Y N) →
      ‖∑ z ∈ strip l h d b, (delta N z:ℂ)*wave α z‖ ≤
        ((N:ℝ)/(level N)^100)/d + (rack N)^9990) →
    ∀ b : ℤ, ∀ l h : ℕ, N ≤ 2*l → h ≤ 15*N → 0 ≤ (l:ℤ)+b → ∀ α : ℝ,
      ‖∑ z ∈ Icc l h, (Crown.compare N b z:ℂ)*wave α z‖ * (level N)^30 ≤ N := by
  apply Eventually.of_forall
  intro N k g est b l h hl hh hb α
  have hL := g.lp
  have hR := g.rp
  let P := (Y N).primesLE
  let f := fun z => (delta N z:ℂ)*wave α z
  let bad := fun z p : ℕ => p ∣ ((z:ℤ)+b).toNat
  have he : (∑ z ∈ Icc l h, (Crown.compare N b z : ℂ)*wave α z) =
      ∑ z ∈ (Icc l h).filter (fun z => ∀ p ∈ P, ¬bad z p), f z := by
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    next hs =>
      have hc : clean N ((z:ℤ)+b).toNat := hs
      rw [Crown.compare,show rough N ((z:ℤ)+b).toNat = 1 from ite_eq_left hc,mul_one]
      rfl
    next hs =>
      have hc : ¬clean N ((z:ℤ)+b).toNat := hs
      rw [Crown.compare,show rough N ((z:ℤ)+b).toNat = 0 from ite_eq_right hc,mul_zero,Complex.ofReal_zero,zero_mul]
  rw [he]
  have sub : P ⊆ (Y N).primesLE := Subset.rfl
  have hsieve := sieve (Icc l h) P bad k g.pos f 0 (20*N*(level N)^2)
    ((N:ℝ)/(level N)^100) ((rack N)^9990)
    (by rw [norm_zero]; positivity) (by positivity) (by positivity)
  specialize hsieve (by
    intro s hs J
    obtain ⟨hd,hd',hsub⟩ := g.shrunk sub hs
    have hpr (p : ℕ) (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primesLE (hsub hp)
    have eq : J = strip l h (qr s) b := by
      ext z
      simp only [J,strip,mem_filter]
      apply and_congr_right
      intro hz
      have hz' := (mem_Icc.mp hz).1
      have hpos : 0 ≤ (z:ℤ)+b := by omega
      rw [qr_div hpr]
      simp only [bad,← Int.natCast_dvd_natCast,Int.toNat_of_nonneg hpos]
    rw [eq,zero_div,sub_zero]
    constructor
    · apply est l h hl hh α _ b hd hd'
      rw [qr,Nat.primeFactors_prod hpr]
      exact fun p hp => (Nat.mem_primesLE.mp (hsub hp)).1
    · have hle : qr s ≤ N := by
        have hh : rack N ≤ (N:ℝ) := by simpa using (g.budget (i := 1) (by decide))
        exact_mod_cast hd'.trans hh
      refine le_trans (sum_le_sum (fun z hz => outerNorm g
        ((mem_Icc.mp (mem_filter.mp hz).1).2.trans hh) α)) ?_
      rw [sum_const,nsmul_eq_mul,strip_eq hd]
      refine (mul_le_mul_of_nonneg_right (box_size hh hd hle) (sq_nonneg _)).trans ?_
      rw [div_mul_eq_mul_div]
      exact le_add_of_nonneg_right (by positivity))
  rw [zero_mul,sub_zero] at hsieve
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hsieve (pow_nonneg hL.le 30)).trans ?_)
  · apply le_of_eq
    congr 3
    ext z
    simp only [mem_filter]
  refine le_trans ?_ (outerBudget g)
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (g.cost P sub) (by positivity))
    (mul_le_mul_of_nonneg_right (g.bill sub) (by positivity))) (by positivity)

private lemma priceAll {N k q d : ℕ} (g : Bank N k) (hq : 0 < q) (hd : 0 < d)
    (D : ℝ) (hdq : (q:ℝ)*D ≤ (rack N)^9980) :
    20*(N:ℝ)*(1/((d:ℝ)*(level N)^200)) +
        q*((N:ℝ)/(((d*q:ℕ):ℝ)*(level N)^200) + (rack N)^3*D) ≤
      ((N:ℝ)/(level N)^100)/d + (rack N)^9990 := by
  have hl := g.lp
  have hr := g.rp
  rw [mul_add (q:ℝ), ← add_assoc, Nat.cast_mul]
  apply add_le_add
  · calc
      _ = 21*(N:ℝ)/((level N)^200*d) := by field_simp; ring
      _ ≤ _ := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hj : 21 ≤ (level N)^100 :=
          le_trans (by linarith only [g.lg]) (le_self_pow₀ g.l (by decide : (100:ℕ) ≠ 0))
        calc
          _ = (N:ℝ)*(21*((level N)^100*d)) := by ring
          _ ≤ (N:ℝ)*((level N)^100*((level N)^100*d)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (by positivity)) (by positivity)
          _ = _ := by rw [← mul_assoc ((level N)^100),← pow_add]
  · rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hdq (by positivity : 0 ≤ (rack N)^3)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (g.l.trans g.r) (by decide)

-- Below -h, the shifted argument truncates to zero, which fails the sieve at 2.
theorem wide : ∀ᶠ N : ℕ in atTop, ∀ h : ℤ, |h| ≤ (N:ℤ) → ∀ l u : ℕ, N ≤ 2*l → u ≤ N →
    ∀ α : ℝ, ‖∑ z ∈ Icc l u, (Crown.compare N h z:ℂ)*wave α z‖ * (level N)^30 ≤ N := by
  filter_upwards [bank, outerWide, transferWide, euler] with N hN ho htr he
  obtain ⟨k,g⟩ := hN
  intro shift _ lo hi hlo hhi θ
  let start := max lo (-shift).toNat
  have ht : 2 ≤ Y N := by
    have h : 2 ≤ (Y N:ℝ) := (le_trans (by norm_num) g.lg).trans
      ((le_self_pow₀ g.l (by decide : (400:ℕ) ≠ 0)).trans g.sq)
    exact_mod_cast h
  have hc : ¬ clean N 0 :=
    fun h => h 2 (Nat.mem_primesLE.mpr ⟨ht,Nat.prime_two⟩) (dvd_zero _)
  have cut : (∑ z ∈ Icc start hi, (Crown.compare N shift z:ℂ)*wave θ z) =
      ∑ z ∈ Icc lo hi, (Crown.compare N shift z:ℂ)*wave θ z := by
    apply sum_subset (Icc_subset_Icc (le_max_left _ _) le_rfl)
    intro z hz he
    simp only [mem_Icc] at hz he
    have hz0 : ((z:ℤ)+shift).toNat = 0 := by omega
    simp [Crown.compare, hz0, rough, hc]
  rw [← cut]
  refine ho k g ?_ shift start hi (by unfold start; omega) (by omega) (by unfold start; omega) θ
  intro l h hl hh α d x hd hd' hs
  obtain ⟨q,a,β,D,Z,hq,hq',hα,hD,hDq,hz,hw,hp⟩ := htr k g l h hl hh α d hd hd'
  let b := ((-x) % d).toNat
  have hm : 0 < d*q := Nat.mul_pos hd hq
  have hr := g.rp
  have hm' : ((d*q:ℕ):ℝ) ≤ (rack N)^501 := by
    rw [Nat.cast_mul,show (501:ℕ) = 500+1 by decide,pow_succ']
    exact mul_le_mul hd' hq' (by positivity) hr.le
  have hmn : d*q ≤ N := by exact_mod_cast hm'.trans (g.budget (by decide))
  let J := (range (d*q)).filter (fun t => t % d = b % d)
  have hcost : (∑ t ∈ J, |deltaM N (d*q) t|) ≤ 1/((d:ℝ)*(level N)^200) :=
    he g.sq g.price.2 q d b hq hd hmn hs
  have hfold := fold (l:=l) (h:=h) (b:=b) hd hq (fun z => (delta N z:ℂ)) α β a hα
  have hj : J.card = q := hfold.1
  rw [strip_eq hd]
  refine hfold.2.trans ?_
  refine (sum_le_sum (s:=J) (fun t _ => gather (b:=t) g hh hm hm' β Z D hz hD hw (hp t))).trans ?_
  rw [sum_add_distrib,← mul_sum, sum_const, nsmul_eq_mul, hj]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 20*(N:ℝ))) _).trans
    (priceAll g hq hd D hDq)

end AsymG
