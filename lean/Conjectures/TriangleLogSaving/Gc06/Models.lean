import Conjectures.TriangleLogSaving.Gc06.Sim
import Conjectures.TriangleLogSaving.Gc06.Fair
import Conjectures.TriangleLogSaving.Gc06.Aligned
import Conjectures.TriangleLogSaving.Gc06.DensePairs
import Conjectures.TriangleLogSaving.Gc06.TestAvg
import Conjectures.TriangleLogSaving.Gc06.Transfer

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open GreenTao

private abbrev Lot := Bool × Bool × Finset ℤ × Finset ℤ × Finset ℤ

private def menus (l : ℕ) : Finset Lot :=
  (univ ×ˢ univ ×ˢ (window l).powerset ×ˢ (window l).powerset ×ˢ (window l).powerset).filter
    fun i => Disjoint i.2.2.1 i.2.2.2.2

variable {N : ℕ} [NeZero N]

private def book (l w : ℕ) (F G H : ℕ → ZMod N → ℝ) (i : Lot) (u : ZMod N × ZMod N) :=
  let v := if i.1 then G else F
  massX l i.2.2.1 i.2.2.2.1 i.2.2.2.2 (v (heads w i.2.1)) (v (heads w (!i.2.1))) (H (heads w i.2.1)) u.1 u.2

private theorem mass_le (l : ℕ) (P Q : Finset ℤ) (f g : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (s d : ZMod N) :
    mass l P Q f g s d ≤ N := by
  suffices mass l P Q f g s d ≤ ∑ _x : ZMod N, (1:ℝ) by simpa using this
  refine sum_le_sum fun x _ => ?_
  unfold test
  split
  · refine le_trans (mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => (hg _).1) zero_le_one) (one_mul 1).le
    · exact prod_le_one₀ (fun _ _ => (hf _).1) (fun _ _ => (hf _).2)
    · exact prod_le_one₀ (fun _ _ => (hg _).1) (fun _ _ => (hg _).2)
  · exact zero_le_one

private theorem realize (l w : ℕ) (c : ℝ) (F G : ℕ → ZMod N → ℝ)
    (hg : ∀ b x, 0 ≤ G b x ∧ G b x ≤ 1)
    (u : ZMod N × ZMod N)
    (hu : ∀ P Q : Finset ℤ, P ⊆ window l → Q ⊆ window l →
      c*N ≤ mass l P Q (F 1) (F (gtW w-1)) u.1 u.2 ∧ c*N ≤ mass l P Q (F (gtW w-1)) (F 1) u.1 u.2)
    (hv : ∀ i ∈ menus l,
      |book l w (pw (dim l) w N) (gtNu (dim l) w N) (fog (dim l) w N) i u - book l w F G (fun _ _ => 1) i u| ≤ min c 1/2*N) :
    Fair l w N (c/2) u.1 u.2 := by
  intro a P Q T hp hq ht hd
  dsimp only
  have small (b : Bool) := hv (b,a,P,Q,T)
    (by simp [menus, hp,hq,ht,hd])
  have l1 := (abs_le.mp (small false)).1
  have l2 := (abs_le.mp (small true)).2
  have Fp : c*N ≤ mass l P Q (F (heads w a)) (F (heads w (!a))) u.1 u.2 := by
    cases a
    · exact (hu P Q hp hq).1
    · exact (hu P Q hp hq).2
  have Gp := mass_le l P Q (G (heads w a)) (G (heads w (!a))) (hg _) (hg _) u.1 u.2
  have one (f g : ZMod N → ℝ) :
      massX l P Q T f g (fun _ => 1) u.1 u.2 = mass l P Q f g u.1 u.2 := by
    simp [massX, mass, testX, test]
  simp only [book,Bool.false_eq_true, ↓reduceIte, one] at l1 l2
  constructor
  · linarith only [Fp,l1,mul_le_mul_of_nonneg_right (min_le_left c 1) (Nat.cast_nonneg (α:=ℝ) N)]
  · linarith only [Gp,l2,mul_le_mul_of_nonneg_right (min_le_right c 1) (Nat.cast_nonneg (α:=ℝ) N),
      Nat.cast_nonneg (α:=ℝ) N]


theorem fair (l : ℕ) (hl : 1 ≤ l) :
   ∃ (w : ℕ) (c u v : ℝ), 5 ≤ w ∧ 0 < c ∧ 0 < u ∧ 0 < v ∧
     ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
       u * log N ≤ selbergG (gtW w) (gtR (dim l) N) ∧
       selbergG (gtW w) (gtR (dim l) N) ≤ v * log N ∧
       ∃ s d : ZMod N, Fair l w N c s d := by
  have hk : 3 ≤ dim l := by rw [dim_eq]; omega
  obtain ⟨α,β,ha,hb,hb1,rich⟩ := aligned (dim l) hk
  obtain ⟨c,hc,m,hm,K₁,dense⟩ := densePairs l hl α β ha hb hb1
  obtain ⟨θ,ht,ok⟩ := rich m hm
  obtain ⟨γ,hg,sim⟩ := simAll (menus l) (min c 1) (lt_min hc zero_lt_one)
  obtain ⟨w₀,tp⟩ := transfer (dim l) hk (apShape l) γ θ hg ht
  let w := max w₀ 5
  obtain ⟨K₂,comp⟩ := tp w (le_max_left _ _)
  obtain ⟨⟨u,v,hu,hv,lev⟩,K₃,pk⟩ := ok w (le_max_right _ _)
  obtain ⟨K₄,scale⟩ := eventually_atTop.1 lev
  refine ⟨w,c/2,u,v,le_max_right _ _,by positivity,hu,hv,K₁+K₂+K₃+K₄,?_⟩
  intro N _ hp hN
  obtain ⟨h1,h2⟩ := scale N (by omega) hp
  refine ⟨h1,h2,?_⟩
  have tr := comp N hp (by omega)
  obtain ⟨F,hF,cut,compF⟩ := tr _ (pwDom (dim l) w N)
  obtain ⟨G,hG,_,compG⟩ := tr (gtNu (dim l) w N)
    (fun _ _ => ⟨selbergNu_nonneg _ _ _ _,le_rfl⟩)
  obtain ⟨t,S,hs,hts⟩ := pk N hp (by omega) F hF cut
  obtain ⟨E,he,good⟩ := dense N hp (by omega) (F 1) (F (gtW w-1))
    (fun _ => (hF _ _).1) (fun _ => (hF _ _).1) t S hs hts
  have hn : 0 < (N:ℝ) := by exact_mod_cast hp.pos
  have h : min c 1 * (N:ℝ)^2 ≤ E.card :=
    (mul_le_mul_of_nonneg_right (min_le_left c _) (sq_nonneg _)).trans he
  suffices ee : ∀ i ∈ menus l, ∀ D : Finset (ZMod N × ZMod N),
      |(∑ a ∈ D, book l w (pw (dim l) w N) (gtNu (dim l) w N) (fog (dim l) w N) i a) -
       ∑ a ∈ D, book l w F G (fun _ _ => 1) i a| ≤ γ * N^3 by
    obtain ⟨a,ha,hv'⟩ := sim _ N hn E h _ _ ee
    exact ⟨a.1,a.2,realize l w c F G hG a (good a ha) hv'⟩
  rintro ⟨b,a,P,Q,T⟩ hPQ D
  simp [menus] at hPQ
  obtain ⟨⟨hP,hQ,hT⟩,hd⟩ := hPQ
  cases b
  · exact testAvg hl _ _ γ compF (heads w a) (heads w (!a)) P Q T hP hQ hT hd D
  · exact testAvg hl _ _ γ compG (heads w a) (heads w (!a)) P Q T hP hQ hT hd D

end TileC
