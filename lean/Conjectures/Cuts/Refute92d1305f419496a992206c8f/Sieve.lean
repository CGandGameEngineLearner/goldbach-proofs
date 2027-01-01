import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Base
import Conjectures.TriangleLogSaving.Gc07

/- Uses tiphereth-a's Gc07 DualSieve319.uniform with strong and weak
   shifts, based on kamyururi's Gf05. The least-factor argument adapts
   our GR05 Loss.clean_weak. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace AsymG
open Crown
open DualSieve319 (strong weak)

theorem clean_weak {n x : ℕ} (hn : 100 ≤ n) (hx : 2 ≤ x) (hc : clean n x) :
    sqrt (log n) < log x.minFac := by
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hgt : Y n < x.minFac := lt_of_not_ge fun he =>
    hc x.minFac (Nat.mem_primesLE.mpr ⟨he,hp⟩) (Nat.minFac_dvd x)
  have H : exp (sqrt (log (23*n : ℝ))) < x.minFac :=
    (Nat.floor_lt (exp_pos _).le).mp hgt
  have hm : log n ≤ log (23*n : ℝ) :=
    log_le_log (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast (show n ≤ 23*n by omega))
  exact (sqrt_le_sqrt hm).trans_lt ((lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mpr H)

private def estimate (n k l i : ℕ) : Prop :=
  ∀ (S W : Finset ℤ), S.card = k → W.card = l → Disjoint S W →
    (∀ a ∈ S, |a| ≤ 2*(n:ℤ)) → (∀ a ∈ W, |a| ≤ 2*(n:ℤ)) →
    ∀ T : Finset ℕ, (∀ x ∈ T, x ≤ n ∧ (∀ a ∈ S, strong n ((x:ℤ)+a)) ∧
      (∀ a ∈ W, weak n ((x:ℤ)+a))) → (T.card:ℝ) ≤ z n i

private lemma estimates (k l i : ℕ) (hk : 0 < k)
    (hi : (i:ℝ)/16 = (k:ℝ)+(l:ℝ)/2-1/16) :
    ∀ᶠ n : ℕ in atTop, estimate n k l i := by
  filter_upwards [eventually_ge_atTop 100,
    DualSieve319.uniform k l hk (1/16) (by norm_num)] with n hn hu
  intro S W hs hw hd hb hc T ht
  have hl : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  unfold z
  rw [le_div_iff₀ (by positivity), hi]
  apply hu (S ∪ W) S subset_union_left (by rw [card_union_of_disjoint hd, hs, hw]) hs
  · intro a ha
    exact (mem_union.mp ha).elim (hb a) (hc a)
  intro x hx
  obtain ⟨h1,h2,h3⟩ := ht x hx
  refine ⟨h1,?_,h2⟩
  intro a ha
  exact (mem_union.mp ha).imp (h2 a) (h3 a)

private lemma cross_le {X Y : Finset ℕ} {d : ℤ} {b : ℝ}
    (h : ∀ T : Finset ℕ, (∀ x ∈ T, x ∈ X ∧ ∃ y ∈ Y, (y:ℤ)-(x:ℤ)=d) →
      (T.card:ℝ) ≤ b) : cross X Y d ≤ b := by
  let P := (X ×ˢ Y).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d
  have hi : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) := by
    rintro ⟨x,y⟩ ha ⟨u,v⟩ hb he
    have h1 : (y:ℤ)-x = d := (mem_filter.mp ha).2
    have h2 : (v:ℤ)-u = d := (mem_filter.mp hb).2
    change x = u at he
    exact Prod.ext he (show y = v by omega)
  change (P.card:ℝ) ≤ b
  rw [← card_image_iff.mpr hi]
  apply h
  intro x hx
  obtain ⟨⟨u,v⟩, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  exact ⟨(mem_product.mp hm).1,v,(mem_product.mp hm).2,he⟩

private lemma core_info {n p : ℕ} (h : p ∈ core n) :
    p ≤ n ∧ strong n (p:ℤ) := by
  simp only [core, band, AsymG.lo, hiB, mem_filter, mem_Icc] at h
  simp only [strong, Int.natAbs_natCast]
  exact ⟨by omega, h.2, by omega⟩

private lemma move_info {n D p : ℕ} (hn : 100 ≤ n) (h : p ∈ move n D) :
    p ≤ n ∧ strong n (p:ℤ) ∧ weak n ((p:ℤ)+D) ∧ n ≤ 4*(p+D) := by
  simp only [move, J, AsymG.lo, hiB, mem_filter, mem_Icc] at h
  simp only [strong, Int.natAbs_natCast, weak, ← Int.natCast_add]
  exact ⟨by omega, ⟨h.2.1, by omega⟩, clean_weak hn (by omega) h.2.2, by omega⟩

private lemma double {n D : ℕ} (hn : 100 ≤ n) (hD : 0 < D) (hDn : D ≤ n)
    (h22 : estimate n 2 2 47) (d : ℤ) (hd : d ∈ Icc (-(n:ℤ)) (n:ℤ))
    (hd0 : d ≠ 0) (hdp : d ≠ D) (hdm : d ≠ -(D:ℤ)) :
    cross (move n D) (move n D) d ≤ z n 47 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  apply cross_le
  intro T ht
  refine h22 {d,0} {d+D,(D:ℤ)} (by simp [hd0]) (by simp [hd0]) ?_ ?_ ?_ T ?_
  · simp only [disjoint_left,mem_insert,mem_singleton]
    intro a h1 h2
    omega
  · simp only [mem_insert,mem_singleton,abs_le]
    intro a ha
    omega
  · simp only [mem_insert,mem_singleton,abs_le]
    intro a ha
    omega
  intro x hx
  obtain ⟨hx',y,hy,he⟩ := ht x hx
  obtain ⟨hb,hs,hw,_⟩ := move_info hn hx'
  obtain ⟨_,hs',hw',_⟩ := move_info hn hy
  have hxy : (x:ℤ)+d = y := by omega
  have hxy' : (x:ℤ)+(d+D) = (y:ℤ)+D := by omega
  simpa [hxy,hxy'] using And.intro hb (And.intro (And.intro hs' hs) (And.intro hw' hw))

private lemma mixed {n : ℕ} (h21 : estimate n 2 1 39) (t w : ℤ)
    (ht : t < 0) (hw : 0 < w) (ht' : -(2*(n:ℤ)) ≤ t) (hw' : w ≤ n)
    (X : Finset ℕ) (hX : ∀ x ∈ X, x ≤ n ∧ strong n x ∧ strong n ((x:ℤ)+t) ∧
      weak n ((x:ℤ)+w)) : (X.card:ℝ) ≤ z n 39 := by
  refine h21 {t,0} {w} (by simp [ht.ne]) (by simp) ?_ ?_ ?_ X ?_
  · simp only [disjoint_left,mem_insert,mem_singleton]
    intro a h1 h2
    omega
  · simp only [mem_insert,mem_singleton,abs_le]
    intro a ha
    omega
  · simp only [mem_singleton,forall_eq,abs_le]
    omega
  intro x hx
  obtain ⟨hb,hs,hs',hwx⟩ := hX x hx
  simpa using And.intro hb (And.intro (And.intro hs' hs) hwx)

private lemma lastShift {n D : ℕ} (hn : 100 ≤ n) (hD : 0 < D) (hDn : D ≤ n)
    (h21 : estimate n 2 1 39) (j : ℤ) (hj : 2*|j| ≤ n) :
    (((move n D).filter fun (p : ℕ) => ∃ a ∈ A n, (p:ℤ)+a=n+j).card:ℝ) ≤ z n 39 := by
  obtain ⟨hj1,hj2⟩ := abs_le.mp (le_refl |j|)
  let t : ℤ := -((n:ℤ)+j)
  have ht : t < 0 := by unfold t; omega
  refine mixed h21 t D ht (by omega) (by unfold t; omega) (by omega) _ ?_
  intro x hx
  obtain ⟨hm,a,ha,he⟩ := mem_filter.mp hx
  obtain ⟨hb,hs,hw,_⟩ := move_info hn hm
  obtain ⟨ha',hp⟩ := mem_filter.mp ha
  have hl := (mem_filter.mp ha').2.1
  have hxa : (x:ℤ)+t = -(a:ℤ) := by unfold t; omega
  have hs' : strong n ((x:ℤ)+t) := by
    rw [hxa]
    simpa only [strong, Int.natAbs_neg, Int.natAbs_natCast] using And.intro hp hl
  exact ⟨hb,hs,hs',hw⟩

theorem sieve : ∀ᶠ n : ℕ in atTop, ((core n).card:ℝ) ≤ z n 15 ∧
   (∀ d ∈ Icc (-(n:ℤ)) (n:ℤ), d ≠ 0 → cross (core n) (core n) d ≤ z n 31) ∧
   (∀ D : ℕ, 0 < D → D ≤ n →
     ((move n D).card:ℝ) ≤ z n 23 ∧
     (((move n D).filter fun p => (p+D).Prime).card:ℝ) ≤ z n 31 ∧
     (∀ d ∈ Icc (-(n:ℤ)) (n:ℤ), d ≠ 0 → d ≠ D → d ≠ -(D:ℤ) → cross (move n D) (move n D) d ≤ z n 47) ∧
     (∀ j : ℤ, 2*|j| ≤ n →
       (((move n D).filter fun (p : ℕ) => ∃ a ∈ A n, (p:ℤ)+a=n+j).card:ℝ) ≤ z n 39)) := by
  filter_upwards [eventually_ge_atTop 100,
    estimates 1 0 15 (by decide) (by norm_num),
    estimates 2 0 31 (by decide) (by norm_num),
    estimates 1 1 23 (by decide) (by norm_num),
    estimates 2 2 47 (by decide) (by norm_num),
    estimates 2 1 39 (by decide) (by norm_num)] with n hn h10 h20 h11 h22 h21
  refine ⟨?_,?_,?_⟩
  · refine h10 {0} ∅ (by simp) (by simp) (by simp) (by simp) (by simp) _ ?_
    intro x hx
    simpa using core_info hx
  · intro d hd hd0
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    apply cross_le
    intro T ht
    refine h20 {d,0} ∅ (by simp [hd0]) (by simp) (by simp) ?_ (by simp) T ?_
    · simp only [mem_insert,mem_singleton,abs_le]
      intro a ha
      omega
    intro x hx
    obtain ⟨hx',y,hy,he⟩ := ht x hx
    have hxy : (x:ℤ)+d = y := by omega
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,hxy,add_zero,
      notMem_empty, false_implies, forall_const, and_true]
    exact ⟨(core_info hx').1,(core_info hy).2,(core_info hx').2⟩
  intro D hD hDn
  have hD0 : (D:ℤ) ≠ 0 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · refine h11 {0} {(D:ℤ)} (by simp) (by simp) (by simp [Ne.symm hD0]) (by simp) ?_ _ ?_
    · simp only [mem_singleton,forall_eq,abs_le]
      omega
    intro x hx
    obtain ⟨hb,hs,hw,_⟩ := move_info hn hx
    simpa using And.intro hb (And.intro hs hw)
  · refine h20 {(D:ℤ),0} ∅ (by rw [card_insert_of_notMem (by simpa only [mem_singleton] using hD0),card_singleton]) (by simp) (by simp) ?_ (by simp) _ ?_
    · simp only [mem_insert,mem_singleton,abs_le]
      intro a ha
      omega
    intro x hx
    obtain ⟨hm,hp⟩ := mem_filter.mp hx
    obtain ⟨hb,hs,_,hl⟩ := move_info hn hm
    have hs' : strong n ((x:ℤ)+D) := by
      rw [← Int.natCast_add]
      simpa only [strong, Int.natAbs_neg, Int.natAbs_natCast] using And.intro hp hl
    simpa using And.intro hb (And.intro hs' hs)
  · exact double hn hD hDn h22
  · exact lastShift hn hD hDn h21

end AsymG
