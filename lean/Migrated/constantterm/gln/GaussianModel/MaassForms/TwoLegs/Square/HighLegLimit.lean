-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.TwoLegs.Square.ThetaCodes
import GaussianModel.MaassForms.TwoLegs.Square.Kernels
import GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm primeClass)

variable {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Z : Flow} {div : Place F → L.Div} {ι : Type}
  {𝒰 : Ultrafilter ℕ} {π : ℕ → Cl F} {R : Set Site}

theorem factors_map {D : PrimeDivisors L Nat.Primes} (h : Factors D div) (φ : Ext L L') : Factors (φ.weak.primes D) fun 𝔭 => φ.div (div 𝔭) := by
  refine ⟨fun _ => φ.div_nonneg (h.nonneg _), fun _ => (φ.divisorDegree_div _).trans (h.divisorDegree_div _), fun ne => by rw [← φ.div_inf, h.div_inf ne, map_zero],
    h.eventually_ddeg_abs_sub_eq_zero.mono fun p e => ?_⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ fun _ => mem_primesAbove.symm, ← e, ← φ.divisorDegree_div]
  simp [abs, φ.div_sup]

theorem IsThetaCode.map {A} (a : IsThetaCode div A) (φ : Ext L L') : IsThetaCode (fun 𝔭 => φ.div (div 𝔭)) fun c => φ (A c) := by
  refine ⟨by simpa using a.near, fun ε e => (a.cheap ε e).imp fun C h c => ?_, by simpa only [← map_smul, φ.distAt_eq] using a.congruent⟩
  obtain ⟨X, b, d, l⟩ := h c
  exact ⟨φ X, φ.bdl_iff.2 b, by simpa using d, by rwa [φ.ht_eq b]⟩

theorem distAt_smul_mono {U : L.Div} (u : 0 ≤ U) (d : 0 < ddeg U) {s t : ℝ} (p : 0 < s) (l : s ≤ t) (X Y : L.Sub Unit) :
    distAt (s • U) X Y ≤ distAt (t • U) X Y := by
  have m : Measurable (order U) := measurable_order U
  refine le_of_mul_le_mul_left ?_ d
  rw [← integral_locDist_mul X Y u p, ← integral_locDist_mul X Y u (p.trans_le l)]
  exact integral_mono (integrable_locDist _ _ (integrable_order _) (m.const_mul _)) (integrable_locDist _ _ (integrable_order _) (m.const_mul _)) fun v =>
    mul_le_mul_of_nonneg_left (monotone_locDist _ _ _ (mul_le_mul_of_nonneg_right l (order_nonneg ..))) (order_nonneg ..)

theorem eventually_distAt (φ : Ext L L') (U : L.Div) :
    ∀ᶠ k : Copy L' L in φ.copies, ∀ X Y : L'.Sub Unit, k.dom X → k.dom Y → distAt U (k X) (k Y) = distAt (φ.div U) X Y := by
  filter_upwards [φ.eventually_vol (ι := (Unit ⊕ Unit) ⊕ Unit) (Sum.elim (fun _ => 0) fun _ => -U)] with k h X Y x y
  simp only [distAt, lenAt, φ.divisorDegree_div, k.emb.rk_eq x, k.emb.rk_eq y]
  rw [← k.emb.map_prod x y, ← k.emb.map_map _ (Class.prod _ x y), h _ (Class.map _ (Class.prod _ x y))]
  congr! 7 with (i | i) <;> simp

theorem IsThetaCode.copy {φ : Ext L L'} {A} (h : Factors Θ.primes div) (a : IsThetaCode (fun 𝔭 => φ.div (div 𝔭)) A) :
    ∀ᶠ k : Copy L' L in φ.copies, IsThetaCode div fun c => k (A c) := by
  have := countable_place (F := F)
  obtain ⟨s, dense⟩ := TopologicalSpace.exists_dense_seq (Cl F)
  choose C X b d low using fun n : ℕ => a.cheap _ (Nat.one_div_pos_of_nat (n := n))
  filter_upwards [φ.eventually_forall_dom a.continuous, eventually_countable_forall.2 fun n : ℕ × ℕ => φ.eventually_dom (X n.1 (s n.2)),
    eventually_countable_forall.2 fun q : ℚ × Place F => eventually_distAt φ ((q.1 : ℝ) • div q.2)] with k dA dX same
  refine ⟨by simpa [dA] using a.near, fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨n, lt⟩ := exists_nat_one_div_lt (half_pos e)
    refine ⟨|C n| * 2, fun c => ?_⟩
    obtain ⟨j, near, pos⟩ := dense.mem_nhds ((Metric.tendsto_nhds.1 (a.continuous.tendsto c) _ (half_pos e)).and
      ((Ideles.continuous_pos.rexp.tendsto c).eventually_le_const (lt_two_mul_self (Real.exp_pos _))))
    have x := dX (n, j)
    refine ⟨_, (k.ht_le x (b ..)).1, ?_, (k.ht_le x (b ..)).2.trans ((low ..).trans ?_)⟩
    · rw [k.emb.dist_eq x (dA c)]; linarith [dist_triangle (X n (s j)) (A (s j)) (A c), d n (s j)]
    · rw [mul_assoc]; exact mul_le_mul (le_abs_self _) pos (by positivity) (by positivity)
  · obtain ⟨t, p, c⟩ := a.congruent ε e
    refine ⟨_, half_pos p, c.mono fun 𝔭 l c j => le_trans ?_ (l c j)⟩
    have log : 0 < Real.log (pnorm 𝔭) := Real.log_pos (mod_cast Ideles.one_lt_pnorm 𝔭)
    have deg : 0 < ddeg (div 𝔭) := h.divisorDegree_div 𝔭 ▸ inv_pos.2 (mod_cast Module.finrank_pos)
    obtain ⟨q, lo, hi⟩ := exists_rat_btwn (show t / 2 * Real.exp (Ideles.pos c) * Real.log (pnorm 𝔭) < t * Real.exp (Ideles.pos c) * Real.log (pnorm 𝔭) by
      gcongr; exact half_lt_self p)
    refine (distAt_smul_mono (h.nonneg 𝔭) deg (by positivity) lo.le ..).trans ?_
    rw [same (q, 𝔭) _ _ (dA _) (dA _), map_smul]
    exact distAt_smul_mono (φ.div_nonneg (h.nonneg 𝔭)) (by rwa [φ.divisorDegree_div]) (lt_trans (by positivity) lo) hi.le ..

def back (V : Cl F → ℝ → L.Sub Unit) (c d : Cl F) : L.Sub Unit := V (c * d) (Real.exp (-Ideles.pos d))

variable (div 𝒰 π R) in
structure IsLimit (N : Cover Θ Z) (V : ι → Cl F → ℝ → L.Sub Unit) (A : ι → Cl F → L.Sub Unit) : Prop where
  code (i) : IsThetaCode div (A i)
  mem (i c) : N.field (A i c)
  on (i) : On R (A i 1)
  invariant {i u} : (∀ c, ∀ s > 0, V i (c * u) s = V i c s) → ∀ c, A i (c * u) = A i c
  tendsto_rk (i c) : Tendsto (fun m => rk (back (V i) c (π m))) 𝒰 (𝓝 (rk (A i c)))
  kernels (I : Finset ι) : ∀ ε > 0, ∃ K, IsKernel N ε K ∧ On Rᶜ K ∧ (∀ i ∈ I, HasSections K ε (A i 1)) ∧
    ∀ (i) {α : Type} (T : Finset α) (c : α → Cl F) (z : α → Z),
      Tendsto (fun m => rk (T.inf fun a => back (V i) (c a) (π m) ⊔ N.act (z a) K)) 𝒰 (𝓝 (rk (T.inf fun a => A i (c a) ⊔ N.act (z a) K)))

end Maass.Legs.Square
