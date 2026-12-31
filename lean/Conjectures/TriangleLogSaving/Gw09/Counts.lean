import Conjectures.TriangleLogSaving.Gw09.Defs
import Conjectures.TriangleLogSaving.Gc07
import Conjectures.TriangleLogSaving.Gv03.Geom

/- Adapted from our GW08 Upper, Params and Offsets, and our GV03 Geom.
Uses DualSieve319 from Gc07 by tiphereth-a and Gu03 by kamyururi. -/
open Finset Filter Real
open scoped Classical
noncomputable section
namespace ExtraS
open DualSieve319

private lemma sumBound (X : Finset ℕ) (T : Finset ℤ) (f : ℤ → Finset ℕ)
    (a b : ℝ) (ha : 0 ≤ a) (h : ∀ x ∈ X, ∃ t ∈ T, x ∈ f t)
    (hf : ∀ t ∈ T, ((f t).card:ℝ)*a ≤ b) :
    (X.card:ℝ)*a ≤ T.card*b := by
  have hc : X.card ≤ ∑ t ∈ T, (f t).card :=
    (card_le_card (show X ⊆ T.biUnion f from fun x hx => mem_biUnion.mpr (h x hx))).trans
      card_biUnion_le
  calc
    _ ≤ (↑(∑ t ∈ T, (f t).card) : ℝ)*a := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha
    _ = ∑ t ∈ T, ((f t).card:ℝ)*a := by rw [Nat.cast_sum, sum_mul]
    _ ≤ ∑ _t ∈ T, b := sum_le_sum hf
    _ = _ := by simp

private lemma uI {n x : ℕ} (h : x ∈ U n) : n ≤ 4*x ∧ 2*x < n :=
  (mem_filter.mp (mem_filter.mp h).1).2

private lemma rough {n x y : ℕ} {t : ℤ} (h : y ∈ U n) (ha : (y:ℤ) = x+t) :
    weak n ((x:ℤ)+(t-n)) := by
  have := uI h
  unfold weak
  rw [show ((x:ℤ)+(t-n)).natAbs = n-y by omega]
  exact (mem_filter.mp h).2

private lemma primeS {n x y : ℕ} {t : ℤ} (h : y ∈ A n) (ha : (y:ℤ) = x+t) :
    strong n ((x:ℤ)+t) := by
  rw [← ha]
  exact ⟨(mem_filter.mp h).2, (mem_filter.mp (mem_filter.mp h).1).2.1⟩

private def extra (n s : ℕ) (t : ℤ) :=
  (elite n s).filter fun (x : ℕ) => ∃ y ∈ U n, (y:ℤ) = x+t

private lemma four (n s t : ℤ) (hn : 0 < n) (hs : 0 < s) (hs' : s < n)
    (ht : t ≠ 0) (ht' : t ≠ s) (hl : -n ≤ t) (hu : t < n) :
    let R : Finset ℤ := {0,0-n,s-n,t-n}
    R.card = 1+3 ∧ ∀ d ∈ R, |d| ≤ 2*n := by
  dsimp only
  constructor
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp only [mem_insert, mem_singleton]; omega
  · intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rw [abs_le]
    rcases hd with rfl|rfl|rfl|rfl <;> omega

theorem scarce (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, Stage n s →
    ∀ F : Finset ℤ, covers n s F →
      ((elite n s).card:ℝ) * (Real.log n)^((5:ℝ)/2 - ε) ≤ 2 * (F.card:ℝ) * n := by
  filter_upwards [uniform 1 3 (by decide) ε he] with n hn
  intro s hs F hF
  have h0 := hF.1
  have hsf := hF.2.1
  have hc := hF.2.2
  have hp := hs.sl
  have hq := hs.sh
  have hn' := hs.hn
  have ha := Real.rpow_nonneg (Real.log_natCast_nonneg n) ((5:ℝ)/2 - ε)
  let X := F.biUnion (extra n s)
  have sub : reaches n s F ⊆ X.image Nat.cast := by
    intro x hx
    obtain ⟨hx,t,ht,y,hy,heq⟩ := mem_filter.mp hx
    simp only [Finset.bind_def, pure, sup_eq_biUnion, mem_biUnion, mem_singleton] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    exact mem_image.mpr ⟨z, mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hz,y,hy,heq⟩⟩,rfl⟩
  have hcX := hc.trans (Nat.mul_le_mul_left 2 ((card_le_card sub).trans card_image_le))
  have hc' : ((elite n s).card:ℝ) ≤ 2*(X.card:ℝ) := by exact_mod_cast hcX
  refine le_trans (mul_le_mul_of_nonneg_right hc' ha) ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (sumBound X F (extra n s) _ (n:ℝ) ha
    (fun _ hx => mem_biUnion.mp hx) ?_) (by norm_num)
  intro t ht
  have ht0 : t ≠ 0 := fun h => h0 (h ▸ ht)
  have hts : t ≠ s := fun h => hsf (h ▸ ht)
  rcases (extra n s t).eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  obtain ⟨hx,y,hy,heq⟩ := mem_filter.mp hx
  have := uI (mem_filter.mp hx).2.1
  have := uI hy
  let R : Finset ℤ := {0, 0-(n:ℤ), (s:ℤ)-n, t-n}
  obtain ⟨hcR,hbR⟩ := four n s t (by omega) (by omega) (by omega) ht0 hts (by omega) (by omega)
  have hh := hn R {0} (by simp [R]) hcR rfl hbR (extra n s t) (by
          intro z hz
          obtain ⟨hz,w,hw,hwz⟩ := mem_filter.mp hz
          obtain ⟨hz,u,v,_⟩ := mem_filter.mp hz
          have hi := uI u
          have hS := primeS (x := z) (t := 0) hz (by omega)
          refine ⟨by omega, ?_, by simpa using hS⟩
          intro d hd
          simp only [R, mem_insert, mem_singleton] at hd
          rcases hd with rfl|rfl|rfl|rfl
          · exact Or.inl hS
          · exact Or.inr (rough u (by omega))
          · exact Or.inr (rough v (by omega))
          · exact Or.inr (rough hw hwz))
  norm_num at hh ⊢
  exact hh

private lemma geomD : ∀ᶠ n : ℕ in atTop, 0 < mD n ∧
    (n:ℝ) ≤ 20 * Real.sqrt (Real.log n) * mD n ∧ 1 ≤ Real.sqrt (Real.log n) := by
  filter_upwards [eventually_ge_atTop 100000,
    CellP.tauTop.eventually (eventually_ge_atTop 200)] with n hn ht
  let t := Real.sqrt (Real.log n)
  change 200 ≤ t at ht
  have ht0 : 0 < t := by linarith
  have ht2 : t^2 = Real.log n := Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  obtain ⟨hm, -, hl⟩ := SiftU3.mLevel n (by omega) (by nlinarith)
  change 0 < mD n at hm
  change n ≤ ⌈8*t⌉₊ * (2 * mD n) at hl
  refine ⟨hm, ?_, show 1 ≤ t by linarith⟩
  · have h : (n:ℝ) ≤ (⌈8*t⌉₊:ℝ) * (2 * (mD n:ℝ)) := by exact_mod_cast hl
    change (n:ℝ) ≤ 20*t*mD n
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 8*t by positivity)]) (by positivity))


private def near (n s : ℕ) (d : ℤ) :=
  (raw n s).filter fun (x : ℕ) => ∃ a ∈ A n, (a:ℤ) = x+d

private lemma offsets (n s : ℕ)
    (hm : 0 < mD n) (hu : (n:ℝ) ≤ 20 * Real.sqrt (Real.log n) * mD n)
    (hl : 1 ≤ Real.sqrt (Real.log n)) :
    ∃ T : Finset ℤ, (T.card:ℝ) ≤ 50 * Real.sqrt (Real.log n) ∧
      (∀ d ∈ T, -(n:ℤ) ≤ 3*d ∧ 2*d ≤ n ∧ d ≠ 0) ∧
      ∀ x ∈ raw n s \ elite n s, ∃ d ∈ T, x ∈ near n s d := by
  let r := n / mD n
  let J := Icc (-(r:ℤ)) (r:ℤ)
  let F := J.image (fun j => j*(mD n:ℤ))
  let T := F.filter fun d => -(n:ℤ) ≤ 3*d ∧ 2*d ≤ n ∧ d ≠ 0
  refine ⟨T, ?_, fun _ hd => (mem_filter.mp hd).2, ?_⟩
  · have cr : (r:ℝ) ≤ 20 * Real.sqrt (Real.log n) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < mD n by exact_mod_cast hm)
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self n (mD n)) hu
    have cj : J.card = 2*r+1 := by
      unfold J
      rw [Int.card_Icc]
      omega
    have ct : T.card ≤ 2*r+1 := (card_filter_le _ _).trans (card_image_le.trans cj.le)
    have ct' : (T.card:ℝ) ≤ 2*(r:ℝ)+1 := by exact_mod_cast ct
    linarith
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨hxA,u,v⟩ := mem_filter.mp hx
  have ix := uI u
  by_contra bad
  apply hn
  refine mem_filter.mpr ⟨hxA,u,v,?_⟩
  intro a ha he
  by_contra ne
  have ia := (mem_filter.mp (mem_filter.mp ha).1).2
  have ca : a / mD n ≤ r := Nat.div_le_div_right (by omega)
  have cx : x / mD n ≤ r := Nat.div_le_div_right (by omega)
  let j : ℤ := ↑(a / mD n) - ↑(x / mD n)
  have za : (0:ℤ) ≤ ↑(a / mD n) := Int.natCast_nonneg _
  have zx : (0:ℤ) ≤ ↑(x / mD n) := Int.natCast_nonneg _
  have hj : j ∈ J := mem_Icc.mpr (by unfold j; omega)
  have eq : (a:ℤ) = x + (j*mD n) := by
    have ea := Nat.div_add_mod a (mD n)
    have ex := Nat.div_add_mod x (mD n)
    unfold j
    rw [sub_mul, mul_comm _ (mD n:ℤ), mul_comm _ (mD n:ℤ), ← Nat.cast_mul, ← Nat.cast_mul]
    omega
  exact bad ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hj,by omega,by omega,by omega⟩,
    mem_filter.mpr ⟨hx,a,ha,eq⟩⟩

private lemma nearSize : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, Stage n s →
    ∀ d : ℤ, -(n:ℤ) ≤ 3*d ∧ 2*d ≤ n ∧ d ≠ 0 →
      ((near n s d).card:ℝ) * (Real.log n)^((2:ℝ)+1/4+1/2) ≤ n := by
  filter_upwards [uniform 2 2 (by decide) (1/4) (by norm_num)] with n hn
  intro s hs d hd
  have h1 := hs.sl
  have h2 := hs.sh
  let R : Finset ℤ := {0,d,0-(n:ℤ),(s:ℤ)-n}
  have hr : R.card = 2+2 := by
    unfold R
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp only [mem_insert, mem_singleton]; omega
  have hh := hn R {0,d} (by simp [R]) hr (by simp [Ne.symm hd.2.2]) (by
    intro a ha
    simp only [R, mem_insert, mem_singleton] at ha
    rw [abs_le]
    rcases ha with rfl|rfl|rfl|rfl <;> omega) (near n s d) (by
      intro x hx
      obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
      obtain ⟨hx,u,v⟩ := mem_filter.mp hx
      have hi := uI u
      have h0 := primeS (x := x) (t := 0) hx (by omega)
      have hd' := primeS hy he
      refine ⟨by omega, ?_, ?_⟩
      · intro a ha
        simp only [R, mem_insert, mem_singleton] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · exact Or.inl h0
        · exact Or.inl hd'
        · exact Or.inr (rough u (by omega))
        · exact Or.inr (rough v (by omega))
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact h0
        · rw [mem_singleton.mp ha]
          exact hd')
  norm_num at hh ⊢
  exact hh

theorem loss : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, Stage n s →
    (((raw n s).card : ℝ) - (elite n s).card) * (Real.log n)^((2:ℝ)+1/4) ≤ 50 * n := by
  filter_upwards [nearSize, geomD] with n hn hg
  intro s hs
  obtain ⟨hm,hu,hl⟩ := hg
  obtain ⟨T,ht,hd,hx⟩ := offsets n s hm hu hl
  have hh := sumBound (raw n s \ elite n s) T (near n s) _ (n:ℝ)
    (Real.rpow_nonneg (Real.log_natCast_nonneg n) ((2:ℝ)+1/4+1/2)) hx
    (fun d h => hn s hs d (hd d h))
  have sub : elite n s ⊆ raw n s := by
    intro x h
    obtain ⟨h,u,v,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h,u,v⟩
  have hpos : 0 < Real.sqrt (Real.log n) := lt_of_lt_of_le zero_lt_one hl
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub),
    Real.rpow_add (Real.sqrt_pos.mp hpos), ← Real.sqrt_eq_rpow, ← mul_assoc] at hh
  apply le_of_mul_le_mul_right _ hpos
  exact hh.trans ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)).trans_eq (by ring))

end ExtraS
