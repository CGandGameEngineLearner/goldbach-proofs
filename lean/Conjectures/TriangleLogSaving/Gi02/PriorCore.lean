import Conjectures.TriangleLogSaving.Gi02.PriorAbel
import Conjectures.TriangleLogSaving.Gi02.PriorWeight
import Conjectures.TriangleLogSaving.Gi02.PriorGeometry

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace FArc

open scoped Topology

open DR AreaH
variable {n H T : ℕ} {a : ℝ}

private theorem cut (g : big T n) (h : Room T n H) (ap : ∀ X, Scale T X → AP T X)
    (ha : near n a (T^400)) :
    ‖wint n H a - wint n 1 a‖ * log n ≤ 2*n := by
  have hn := g.scale.start
  have hb : (n-1)/4+1 ≤ (n-1)/2+1 := by omega
  let f : ℕ → ℝ := fun x => pulse H x - pulse 1 x
  have h1 (m : ℕ) (hm : m ≤ n) : ‖FT m f a‖ * log n ≤ n :=
    (mul_le_mul_of_nonneg_left (g.2.1.trans
      (le_self_pow₀ g.scale.one (by decide : 2000 ≠ 0))) (norm_nonneg _)).trans
        (firsts g h (roomOne g) ap hm ha)
  have eq : wint n H a - wint n 1 a =
      FT ((n-1)/2+1) f a - FT ((n-1)/4+1) f a := by
    rw [wint,wint,← sum_sub_distrib,FT,FT,← sum_Ico_eq_sub _ hb]
    refine sum_congr rfl fun x _ => ?_
    rw [← sub_mul,← Complex.ofReal_sub]
  have hL : 0 < log n := by linarith [g.scale.huge,g.2.2.1]
  rw [eq]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hL.le).trans
  rw [add_mul,two_mul]
  exact add_le_add (h1 _ (by omega)) (h1 _ (by omega))

private theorem close (g : big T n) (h : Room T n H) (ap : ∀ X, Scale T X → AP T X)
    (ha : near n a (T^400)) :
    ‖(H:ℂ)*(log ((n:ℝ)/H):ℂ)*signal n H a - (log n:ℂ)*signal n 1 a‖ * log n ≤ 2002*n := by
  have h0 := unwedge g (roomOne g) ap a
  simp only [Nat.cast_one,div_one,one_mul] at h0
  have hL : 0 < log n := by linarith [g.scale.huge,g.2.2.1]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ (wint n H a) _) hL.le).trans
  rw [add_mul]
  have h2 := mul_le_mul_of_nonneg_right
    (norm_sub_le_norm_sub_add_norm_sub (wint n H a) (wint n 1 a) ((log n:ℂ)*signal n 1 a)) hL.le
  rw [add_mul,norm_sub_rev (wint n 1 a)] at h2
  linarith only [h0, h2, cut g h ap ha, unwedge g h ap a]

theorem signalBound : ∀ (n T : ℕ), big T n → (∀ X, Scale T X → AP T X) →
    ∀ a : ℝ, ‖signal n 1 a‖*log n ≤ 1000*(n:ℝ) := by
  intro n T g ap a
  have h0 := unwedge g (roomOne g) ap a
  simp only [Nat.cast_one,div_one,one_mul] at h0
  have hL : 10 ≤ log n := by linarith [g.scale.huge,g.2.2.1]
  have hn := g.scale.start
  have hp : 0 ≤ (n:ℝ) := by positivity
  have hh : ‖wint n 1 a‖ ≤ 2*n := by
    have hi1 : ∀ d : ℕ, 1 ≤ T^d := fun d => Nat.one_le_pow d T g.scale.pos
    have hq := ap _ g.scale 1 0 0 n le_rfl (hi1 400)
      (by omega) le_rfl
    simp only [Nat.Ico_zero_eq_range,Nat.mod_one,Nat.totient_one,
      Nat.sub_zero,Nat.cast_one,div_one,filter_true] at hq
    have hi := (le_abs_self _).trans <| (le_mul_of_one_le_right (abs_nonneg _)
      (one_le_pow₀ g.scale.one)).trans hq
    have hw (x : ℕ) : 0 ≤ wt x := by
      unfold wt
      split
      · rename_i hx
        exact log_nonneg (by exact_mod_cast hx.pos)
      · exact le_rfl
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_e, mul_one, pulse, one_dvd, ite_true, Nat.div_one,
      Nat.cast_one,one_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (hw _)]
    refine (sum_le_sum_of_subset_of_nonneg (t := range n) ?_ (fun x _ _ => hw x)).trans ?_
    · intro x hx
      simp only [mem_Ico,mem_range] at *
      omega
    · split at hi <;> linarith
  have ht := norm_sub_norm_le ((log n:ℂ)*signal n 1 a) (wint n 1 a)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < log n)] at ht
  linarith only [ht,hh,h0,mul_le_mul_of_nonneg_left hL
    (norm_nonneg ((log n:ℂ)*signal n 1 a - wint n 1 a)),hp]


theorem shift : ∀ (n T : ℕ), big T n → (∀ X, Scale T X → AP T X) →
    ∀ a : ℝ, near n a (T^400) → ∀ (hi j : Bool) (η : ℝ), |η| ≤ margin n →
    ∀ p ∈ part n hi η, ∀ r ∈ mults n p η j,
      ‖signal n (p*r) a - (((1/(p:ℝ))*(1/(r:ℝ))*(1/(1-lv n p-lv n r)):ℝ):ℂ)*signal n 1 a‖ *
        (log n)^2 ≤ 20000*(n:ℝ)*(1/(p:ℝ))*(1/(r:ℝ)) := by
  intro n T g ap a ha hi j η hη p hp r hr
  obtain ⟨hs,hx,he⟩ := room g hi j hη hp hr
  have h := close g hs ap ha
  have hl : 0 < log n := by linarith [g.scale.huge,g.2.2.1]
  have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_mul_pos_right hs.pos
  have pr : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_mul_pos_left hs.pos
  set d := 1-lv n p-lv n r
  have hd : 0 < d := by linarith
  let u := signal n (p*r) a
  let v := signal n 1 a
  let A := (1/(p:ℝ))*(1/(r:ℝ))*(1/d)
  have eq : ((p*r:ℕ):ℂ)*(log ((n:ℝ)/(p*r:ℕ)):ℂ)*u - (log n:ℂ)*v =
      ((p:ℂ)*r*d*(log n:ℂ))*(u-(A:ℂ)*v) := by
    have hu : (p:ℂ)*r*d*(A:ℂ) = 1 := by
      have hu' : (p:ℝ)*r*d*A = 1 := by unfold A; field_simp
      exact_mod_cast hu'
    rw [he, Nat.cast_mul, Complex.ofReal_mul, mul_sub, ← mul_assoc _ (A:ℂ),
      mul_right_comm ((p:ℂ)*r*d) (log n:ℂ) (A:ℂ),hu,one_mul]
    ring
  rw [eq,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos hd,Complex.norm_natCast,
    Complex.norm_natCast] at h
  change ‖u-(A:ℂ)*v‖ * (log n)^2 ≤ _
  have hn : 0 ≤ (n:ℝ) := by positivity
  field_simp
  linarith only [h,hn,mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ (p:ℝ)*r*‖u-(A:ℂ)*v‖*(log n)^2)]

end FArc
