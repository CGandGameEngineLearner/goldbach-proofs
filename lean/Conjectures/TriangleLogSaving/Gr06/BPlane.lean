import Conjectures.TriangleLogSaving.Gr06.BPlaneRows
import Conjectures.TriangleLogSaving.Gr06.BStrong
import Conjectures.TriangleLogSaving.Gr06.BWeighted
import Conjectures.TriangleLogSaving.Gr06.BFee

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Plane with its original credits.
-- Uses our GR05 Bank and the strengthened progression and weighted sieve estimates.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineV
open Crown PlaneAux

private lemma planeNum {L X U : ℝ} {k : ℕ} (hl : 100 ≤ L) (hu : U ≤ L^260)
    (hk : L^4102 ≤ (2:ℝ)^k) :
    (10*X^2/L^2000 + 2*(200*X^2*L)/2^k)*U ≤ X^2/L^500 := by
  have hp : 0 < L := by linarith
  have ho : 1 ≤ L := by linarith
  have cut : L^2001 ≤ (2:ℝ)^k := (pow_le_pow_right₀ ho (by decide : 2001 ≤ 4102)).trans hk
  have room : 410 ≤ L^1240 :=
    le_trans (by nlinarith : 410 ≤ L^2) (pow_le_pow_right₀ ho (by decide))
  calc
    _ ≤ (10*X^2/L^2000 + 2*(200*X^2*L)/L^2001)*L^260 :=
      mul_le_mul_of_nonneg_left hu (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (add_le_add_right
          (div_le_div_of_nonneg_left (by positivity) (by positivity) cut) _) (by positivity))
    _ = X^2/L^500*(410/L^1240) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr room)

private lemma planeBill {X d r M : ℝ} (hd : 0 < d) (hx : 0 ≤ X)
    (hc : M ≤ d^2*r) : M*(X/d^2) ≤ X*r :=
  (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ X/d^2)).trans_eq (by field_simp)

theorem plane : ∀ᶠ N : ℕ in atTop,
    ∀ (T : ℕ) (a b c : ℤ), T ≤ N → a ≠ 0 → b ≠ 0 → |a| ≤ 20 → |b| ≤ 20 →
    (∀ i ∈ range T, ∀ j ∈ range T, c + a*i+b*j ∈ Set.Icc (8*(N:ℤ)) (15*N)) →
    ∀ (f g : ℕ → ℝ), (∀ i ∈ range T, |f i| ≤ 1) → (∀ j ∈ range T, |g j| ≤ 1) →
    ∀ (R : Finset (ℤ × ℤ × ℤ)), R.card ≤ 130 →
    let I := (range T ×ˢ range T).filter fun z =>
      ∀ r ∈ R, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ r.1 + r.2.1*z.1 + r.2.2*z.2
    |∑ z ∈ I, delta N (c+a*z.1+b*z.2).toNat * f z.1 * g z.2| ≤ (N:ℝ)^2 / (level N)^500 := by
  filter_upwards [bank,StrongAux.ratesStrong,strong] with N hn hr hs
  obtain ⟨k₀,h⟩ := hn
  obtain ⟨_,_,k,hk,hcut,hpay⟩ := hr
  have hl := h.lp
  intro T a b c ht ha hb haa hbb hz f g hf hg R hc I
  let P := (Y N).primesLE
  let D := range T ×ˢ range T
  let F := term N a b c f g
  have ie : I = D.filter (fun z => ∀ p ∈ P, ¬hit R z p) := by
    ext z
    simp only [I,D,P,mem_filter,hit,not_exists,not_and]
    grind
  rw [ie]
  by_cases he : (D.filter (fun z => ∀ p ∈ P, ¬hit R z p)).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty,abs_zero]
    positivity
  obtain ⟨w,hw⟩ := he
  have hw' := (mem_filter.mp hw).2
  have part (s : Finset ℕ) (hm : s ∈ tiny P k) :
      let J := D.filter fun z => ∀ p ∈ s, hit R z p
      |(∑ z ∈ J, F z) - 0*(∏ p ∈ s, 130/(p:ℝ))| ≤
          (10*(N:ℝ)^2/(level N)^2000)*(∏ p ∈ s, 130/(p:ℝ))+0 ∧
        (∑ z ∈ J, |F z|) ≤ (200*(N:ℝ)^2*level N)*(∏ p ∈ s, 130/(p:ℝ))+0 := by
    intro J
    obtain ⟨hd,hm',hsub⟩ := tiny_le h.y (show P ⊆ (Y N).primesLE from Subset.rfl) hm
    have hpr (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primesLE (hsub hp)
    have hdq : (qr s:ℝ) ≤ rack N := le_trans (by exact_mod_cast hm') hpay
    have hdn : qr s ≤ N := by
      exact_mod_cast hdq.trans (show rack N ≤ (N:ℝ) by simpa using h.budget (i := 1) (by decide))
    have hfac : ∀ p ∈ (qr s).primeFactors, p ≤ Y N := by
      rw [qr,Nat.primeFactors_prod hpr]
      exact fun _ hp => Nat.le_of_mem_primesLE (hsub hp)
    let B := J.image (remPair (qr s))
    have maps : ∀ z ∈ J, remPair (qr s) z ∈ B := fun _ hz' => mem_image_of_mem _ hz'
    have hb' (u : ℕ × ℕ) (hu : u ∈ B) :
        u.1 < qr s ∧ u.2 < qr s ∧ ∀ p ∈ s, hit R u p := by
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hu
      exact ⟨Nat.mod_lt _ hd,Nat.mod_lt _ hd,fun p hp =>
        (reduceHit hp R z).mpr ((mem_filter.mp hz').2 p hp)⟩
    have hbox := boxes R hc s hpr w (fun p hp => hw' p (hsub hp)) B hb'
    have hrow := PlaneAux.fiber h hd hdn (fun r => hs _ r hd hdq hfac) a b c ha hb haa hbb hz f g hf hg
    simp only [zero_mul,sub_zero,add_zero]
    constructor
    · rw [← sum_fiberwise_of_maps_to maps]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (b := ∑ _u ∈ B, 10*(N:ℝ)^2/(level N)^2000/(qr s:ℝ)^2) ?_ ?_
      · refine sum_le_sum fun u hu => ?_
        rw [sumRow ht R s hd u (hb' u hu) F]
        exact (hrow u.1 u.2).1
      rw [sum_const,nsmul_eq_mul]
      exact planeBill (by positivity) (by positivity) hbox
    rw [← sum_fiberwise_of_maps_to maps]
    refine le_trans (b := ∑ _u ∈ B, 200*(N:ℝ)^2*level N/(qr s:ℝ)^2) ?_ ?_
    · refine sum_le_sum fun u hu => ?_
      rw [sumRow ht R s hd u (hb' u hu) (fun z => |F z|)]
      exact (hrow u.1 u.2).2
    rw [sum_const,nsmul_eq_mul]
    exact planeBill (by positivity) (by positivity) hbox
  have ht' := weighted D P (hit R) k hk F 0 (200*(N:ℝ)^2*level N)
    (10*(N:ℝ)^2/(level N)^2000) 0 (by rw [abs_zero]; positivity) (by positivity)
    le_rfl (fun p => 130/(p:ℝ)) (fun _ _ => by positivity) part
  simp only [zero_mul,sub_zero,mul_zero,add_zero] at ht'
  exact ht'.trans (planeNum h.lg (fee h P Subset.rfl) hcut)

end EngineV
