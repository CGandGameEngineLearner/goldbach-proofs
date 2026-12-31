import Conjectures.TriangleLogSaving.Gw08.Defs
import Conjectures.TriangleLogSaving.Gc07

/- Uses DualSieve319 from Gc07 by tiphereth-a and Gf05 by kamyururi. -/

open Finset Filter Real
open scoped Classical
noncomputable section
namespace ReflectP
open DualSieve319

def rival (n : ℕ) (d : ℤ) (Y : Finset ℕ) :=
  Y.filter fun (x : ℕ) => ∃ a ∈ A n, (a:ℤ) = x+d

private def fits (n q s : ℕ) (x : ℕ) :=
  x ∈ U n ∧ x+q ∈ U n ∧ x+(q+s) ∈ U n ∧ x+(2*q+s) ∈ U n

private lemma geo {n q s : ℕ} (hq : 0 < q) (hs : 0 < s) (hc : 2*(2*q+s) < n) :
    (roots n q s).card = 4 ∧ ∀ a ∈ roots n q s, |a| ≤ 2*(n:ℤ) ∧ 3*a < -(n:ℤ) := by
  constructor
  · unfold roots
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp only [mem_insert, mem_singleton]; omega
  · intro a ha
    simp only [roots, mem_insert, mem_singleton] at ha
    rw [abs_le]
    omega

private lemma uI {n x : ℕ} (h : x ∈ U n) : n ≤ 4*x ∧ 2*x < n :=
  (mem_filter.mp (mem_filter.mp h).1).2

private lemma rough {n x t : ℕ} {a : ℤ} (h : x+t ∈ U n) (ha : a = (t:ℤ)-n) :
    weak n ((x:ℤ)+a) := by
  have := uI h
  unfold weak
  rw [show ((x:ℤ)+a).natAbs = n-(x+t) by omega]
  exact (mem_filter.mp h).2

private lemma fitW {n q s x : ℕ} (h : fits n q s x) :
    x ≤ n ∧ ∀ a ∈ roots n q s, weak n ((x:ℤ)+a) := by
  have := uI h.1
  refine ⟨by omega, ?_⟩
  intro a ha
  simp only [roots, mem_insert, mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact rough (t := 0) h.1 (by omega)
  · exact rough h.2.1 rfl
  · exact rough h.2.2.1 (by omega)
  · exact rough h.2.2.2 (by omega)

private lemma isStrong {n x : ℕ} {d : ℤ} (h : ∃ a ∈ A n, (a:ℤ) = x+d) :
    strong n ((x:ℤ)+d) := by
  obtain ⟨a,ha,he⟩ := h
  rw [← he]
  exact ⟨(mem_filter.mp ha).2, (mem_filter.mp (mem_filter.mp ha).1).2.1⟩

private lemma mix (k : ℕ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ, 0 < q → 0 < s → 2*(2*q+s) < n →
    ∀ D : Finset ℤ, D.card = k → (∀ d ∈ D, -(n:ℤ) ≤ 3*d ∧ 2*d ≤ n) →
    ∀ X : Finset ℕ, (∀ x ∈ X, fits n q s x ∧ ∀ d ∈ D, strong n ((x:ℤ)+d)) →
    (X.card:ℝ)*(Real.log n)^((k:ℝ)+2-ε) ≤ n := by
  filter_upwards [uniform k 4 hk ε he] with n hn
  intro q s hq hs hc D hd hb X hx
  obtain ⟨hr,hb'⟩ := geo hq hs hc
  have hdis : Disjoint D (roots n q s) := by
    apply disjoint_left.mpr
    intro a ha ha'
    exact (not_lt_of_ge (hb a ha).1) (hb' a ha').2
  have hh := hn (D ∪ roots n q s) D subset_union_left
    (by rw [card_union_of_disjoint hdis, hd, hr]) hd (by
      intro a ha
      rcases mem_union.mp ha with h|h
      · have := hb a h
        rw [abs_le]
        omega
      · exact (hb' a h).1) X (by
        intro x h
        obtain ⟨hf,ht⟩ := hx x h
        obtain ⟨hle,hw⟩ := fitW hf
        refine ⟨hle, ?_, ht⟩
        intro a ha
        rcases mem_union.mp ha with ha|ha
        · exact Or.inl (ht a ha)
        · exact Or.inr (hw a ha))
  norm_num at hh
  exact hh

theorem lose : ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ, Params n q s →
    ∀ d : ℤ, -(n:ℤ) ≤ 3*d → 2*d ≤ n → d ≠ q →
    ((rival n d (base n q s)).card:ℝ)*(Real.log n)^((3:ℝ)-1/8) ≤ n ∧
    ((rival n d (hits q (base n q s))).card:ℝ)*(Real.log n)^((4:ℝ)-1/8) ≤ n := by
  filter_upwards [mix 1 (by decide) (1/8) (by norm_num),
    mix 2 (by decide) (1/8) (by norm_num)] with n h1 h2
  intro q s hp d hl hu hd
  have := hp.lo
  have := hp.hi
  have := hp.sl
  have := hp.sh
  have := hp.hn
  have hq : 0 < q := by omega
  have hs : 0 < s := by omega
  have hc : 2*(2*q+s) < n := by omega
  constructor
  · have hh := h1 q s hq hs hc {d} rfl (by simp [hl,hu]) (rival n d (base n q s)) (by
      intro x hx
      obtain ⟨hb,ha⟩ := mem_filter.mp hx
      exact ⟨(mem_filter.mp hb).2, by simpa using isStrong ha⟩)
    norm_num at hh ⊢
    exact hh
  · have hh := h2 q s hq hs hc {d,(q:ℤ)} (by simp [hd]) (by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      omega) (rival n d (hits q (base n q s))) (by
        intro x hx
        obtain ⟨hb,ha⟩ := mem_filter.mp hx
        obtain ⟨hc',hp'⟩ := mem_filter.mp hb
        have hf : fits n q s x := (mem_filter.mp hc').2
        refine ⟨hf, ?_⟩
        intro a h
        rcases mem_insert.mp h with rfl|h
        · exact isStrong ha
        · rw [mem_singleton.mp h, ← Int.natCast_add]
          exact ⟨hp', (uI hf.2.1).1⟩)
    norm_num at hh ⊢
    exact hh

private lemma weakOnly (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ, 0 < q → 0 < s → 2*(2*q+s) < n →
    ∀ X : Finset ℕ, (∀ x ∈ X, fits n q s x) →
    (X.card:ℝ)*(Real.log n)^((2:ℝ)-ε) ≤ n := by
  obtain ⟨c,C,hc,hC,N,hN⟩ := Conjectures.TriangleLogSaving.Gf05
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1024,
    (Real.tendsto_sqrt_atTop.comp lim).eventually_ge_atTop (4/c),
    lim.eventually (main_negligible 4 ε C he hC), lim.eventually_gt_atTop 1]
    with n hn hn' hsize hlog hnL
  intro q s hq hs ht X hx
  let L := Real.log n
  change 1 < L at hnL
  have hL : 0 < L := by linarith
  change 4/c ≤ Real.sqrt L at hsize
  change 8*(C*Real.log L)^4 ≤ L^ε at hlog
  obtain ⟨hr,hb⟩ := geo hq hs ht
  have hmain := hN n hn hn' (roots n q s) (card_pos.mp (by omega))
    (by rw [hr, mul_comm]; norm_num; exact (div_le_iff₀ hc).mp hsize)
    (fun a ha => (hb a ha).1)
  rw [hr] at hmain
  have hX : (X.card:ℝ) ≤ (n:ℝ)*(C*Real.log L/Real.sqrt L)^4 := by
    refine le_trans ?_ hmain
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun x : ℕ => (x:ℤ)) ?_ (Int.ofNat_injective.injOn)
    intro x h
    obtain ⟨hl,hw⟩ := fitW (hx x h)
    exact mem_filter.mpr ⟨by simp; omega,hw⟩
  calc
    _ ≤ (n:ℝ)*(C*Real.log L/Real.sqrt L)^4 * L^((2:ℝ)-ε) :=
      mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hL.le _)
    _ = (n:ℝ)*((C*Real.log L)^4 / L^ε) := by
      rw [div_pow, show (Real.sqrt L)^4 = L^2 by
        rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt hL.le],
        Real.rpow_sub hL, Real.rpow_two]
      field_simp
    _ ≤ n := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [Even.pow_nonneg (show Even 4 from by decide) (C*Real.log L)]))

theorem upper (ε : ℝ) (he : 0 < ε) :
   ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ, ∀ X : Finset ℕ, block n q s X →
    (X.card:ℝ)*(Real.log n)^((2:ℝ)-ε) ≤ n ∧
    ((A n ∩ shift X q).card:ℝ)*(Real.log n)^((3:ℝ)-ε) ≤ n := by
  filter_upwards [weakOnly ε he, mix 1 (by decide) ε he] with n hw hm
  intro q s X hb
  obtain ⟨hq,hs,_,_,_,hu,_⟩ := hb
  have hf (x : ℕ) (hx : x ∈ X) : fits n q s x := by
    have mem (t : ℕ) : x+t ∈ shift X t := mem_image_of_mem _ hx
    exact ⟨hu (mem_union_left _ (mem_union_left _ (mem_union_left _ hx))),
      hu (mem_union_right _ (mem_union_right _ (mem q))),
      hu (mem_union_left _ (mem_union_right _ (mem (q+s)))),
      hu (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem (2*q+s)))))⟩
  rcases X.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp [shift]
  have := uI (hf x hx).2.2.2
  have hc : 2*(2*q+s) < n := by omega
  refine ⟨hw q s hq (by omega) hc X hf, ?_⟩
  have ht := hm q s hq (by omega) hc {(q:ℤ)} rfl (by
    intro a ha
    rw [mem_singleton.mp ha]
    omega) (hits q X) (by
      intro y hy
      obtain ⟨hY,hp⟩ := mem_filter.mp hy
      refine ⟨hf y hY, ?_⟩
      intro a ha
      rw [mem_singleton.mp ha, ← Int.natCast_add]
      exact ⟨hp, (uI (hf y hY).2.1).1⟩)
  norm_num at ht
  have hsub : A n ∩ shift X q ⊆ shift (hits q X) q := by
    intro y hy
    obtain ⟨ha,hb'⟩ := mem_inter.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb'
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,(mem_filter.mp ha).2⟩)
  have hcard := (card_le_card hsub).trans card_image_le
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)) ht

end ReflectP
