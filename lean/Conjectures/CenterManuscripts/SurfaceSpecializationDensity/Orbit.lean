import Mathlib
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.Plane

/-!
# Vieta involutions on integer points

* `vieta` : same body as `SurfaceCore.vieta`.
* `pair_step` : alternating two involutions on a positive point strictly increases
  both changed coordinates when `K` dominates the linear coefficients.
* `iter_props` : the iterates keep these properties.
* `exists_period` : iterates return to the starting residue class modulo `d`.
-/

namespace SurfaceSpecializationDensity

/-- The Vieta involution changing coordinate `i` (same body as `SurfaceCore.vieta`). -/
def vieta {R : Type*} [CommRing R] (K a b c : R) (i : Fin 3) (p : Fin 3 → R) : Fin 3 → R :=
  fun j => if j = i then
    (if i = 0 then K * p 1 * p 2 + a - p 0
     else if i = 1 then K * p 0 * p 2 + b - p 1
     else K * p 0 * p 1 + c - p 2)
  else p j

section ring

variable {R : Type*} [CommRing R] (K a b c : R)

theorem vieta_invol (i : Fin 3) (p : Fin 3 → R) : vieta K a b c i (vieta K a b c i p) = p := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [vieta]

theorem mk_vieta (i : Fin 3) (p : Fin 3 → R) : mk K a b c (vieta K a b c i p) = mk K a b c p := by
  fin_cases i <;> simp [vieta, mk] <;> ring

theorem vieta_map {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin 3) (p : Fin 3 → R) :
    (fun j => φ (vieta K a b c i p j)) = vieta (φ K) (φ a) (φ b) (φ c) i (fun j => φ (p j)) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [vieta]

theorem mk_map {S : Type*} [CommRing S] (φ : R →+* S) (p : Fin 3 → R) :
    φ (mk K a b c p) = mk (φ K) (φ a) (φ b) (φ c) (fun j => φ (p j)) := by
  simp [mk]

/-- Two involutions, `u` first. -/
def pairT (u v : Fin 3) (p : Fin 3 → R) : Fin 3 → R := vieta K a b c v (vieta K a b c u p)

theorem mk_pairT (u v : Fin 3) (p : Fin 3 → R) : mk K a b c (pairT K a b c u v p) = mk K a b c p := by
  simp [pairT, mk_vieta]

theorem pairT_map {S : Type*} [CommRing S] (φ : R →+* S) (u v : Fin 3) (p : Fin 3 → R) :
    (fun j => φ (pairT K a b c u v p j)) = pairT (φ K) (φ a) (φ b) (φ c) u v (fun j => φ (p j)) := by
  unfold pairT
  rw [vieta_map, vieta_map]

theorem pairT_bij (u v : Fin 3) : Function.Bijective (pairT K a b c u v) := by
  have h1 : Function.Bijective (vieta K a b c u) :=
    Function.Involutive.bijective (fun p => vieta_invol K a b c u p)
  have h2 : Function.Bijective (vieta K a b c v) :=
    Function.Involutive.bijective (fun p => vieta_invol K a b c v p)
  exact h2.comp h1

end ring

/-- The numerical heart of the growth estimate. -/
theorem num_step (K α β x y z x' y' : ℤ) (hα : |α| + 3 ≤ K) (hβ : |β| + 3 ≤ K)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hz : 1 ≤ z)
    (hx' : x' = K * (y * z) + α - x) (hy' : y' = K * (x' * z) + β - y) : y < x' ∧ x' < y' := by
  have hy : 1 ≤ y := le_trans hx hxy
  have hyz : y ≤ y * z := by nlinarith
  have hyz1 : 1 ≤ y * z := le_trans hy hyz
  have ha1 : -α ≤ |α| := neg_le_abs α
  have ha2 : |α| ≤ |α| * (y * z) := le_mul_of_one_le_right (abs_nonneg α) hyz1
  have hk1 : 2 * (y * z) ≤ (K - |α| - 1) * (y * z) := by nlinarith
  have h1 : y < x' := by nlinarith
  refine ⟨h1, ?_⟩
  have hx1 : 1 ≤ x' := by linarith
  have hxz : x' ≤ x' * z := by nlinarith
  have hxz1 : 1 ≤ x' * z := le_trans hx1 hxz
  have hb1 : -β ≤ |β| := neg_le_abs β
  have hb2 : |β| ≤ |β| * (x' * z) := le_mul_of_one_le_right (abs_nonneg β) hxz1
  have hk2 : 2 * (x' * z) ≤ (K - |β| - 1) * (x' * z) := by nlinarith
  nlinarith

/-- Invariant along an alternation: positive coordinates, and the coordinate
changed first is not larger than the other one of the pair. -/
def Inv (u v : Fin 3) (p : Fin 3 → ℤ) : Prop := (∀ i, 1 ≤ p i) ∧ p u ≤ p v

/-- The step in abstract form. -/
theorem step_gen (K α β : ℤ) (hα : |α| + 3 ≤ K) (hβ : |β| + 3 ≤ K) (u v l : Fin 3)
    (hcov : ∀ i, i = u ∨ i = v ∨ i = l) (p p' : Fin 3 → ℤ) (hp : Inv u v p)
    (hu : p' u = K * (p v * p l) + α - p u) (hv : p' v = K * (p' u * p l) + β - p v)
    (hl : p' l = p l) :
    Inv u v p' ∧ p u < p' u ∧ p v < p' v ∧ p' l = p l := by
  obtain ⟨hpos, hle⟩ := hp
  obtain ⟨h1, h2⟩ := num_step K α β (p u) (p v) (p l) (p' u) (p' v) hα hβ (hpos u) hle (hpos l) hu hv
  refine ⟨⟨fun i => ?_, by linarith⟩, by linarith, by linarith, hl⟩
  rcases hcov i with h | h | h
  · rw [h]; linarith [hpos v]
  · rw [h]; linarith [hpos v]
  · rw [h, hl]; exact hpos l

/-- Domination of `K` over the linear coefficients. -/
def Dom (K a b c : ℤ) : Prop := |a| + 3 ≤ K ∧ |b| + 3 ≤ K ∧ |c| + 3 ≤ K

theorem pair_step (K a b c : ℤ) (hD : Dom K a b c) (u v : Fin 3) (huv : u ≠ v)
    (p : Fin 3 → ℤ) (hp : Inv u v p) :
    Inv u v (pairT K a b c u v p) ∧ p u < pairT K a b c u v p u ∧
      p v < pairT K a b c u v p v ∧
      ∀ l, l ≠ u → l ≠ v → pairT K a b c u v p l = p l := by
  obtain ⟨hKa, hKb, hKc⟩ := hD
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · obtain ⟨h1, h2, h3, h4⟩ := step_gen K a b hKa hKb 0 1 2 (by decide) p
      (pairT K a b c 0 1 p) hp (by simp [pairT, vieta]; ring) (by simp [pairT, vieta]; ring)
      (by simp [pairT, vieta])
    refine ⟨h1, h2, h3, fun l hl1 hl2 => ?_⟩
    fin_cases l <;> simp_all
  · obtain ⟨h1, h2, h3, h4⟩ := step_gen K a c hKa hKc 0 2 1 (by decide) p
      (pairT K a b c 0 2 p) hp (by simp [pairT, vieta]; ring) (by simp [pairT, vieta]; ring)
      (by simp [pairT, vieta])
    refine ⟨h1, h2, h3, fun l hl1 hl2 => ?_⟩
    fin_cases l <;> simp_all
  · obtain ⟨h1, h2, h3, h4⟩ := step_gen K b a hKb hKa 1 0 2 (by decide) p
      (pairT K a b c 1 0 p) hp (by simp [pairT, vieta]; ring) (by simp [pairT, vieta]; ring)
      (by simp [pairT, vieta])
    refine ⟨h1, h2, h3, fun l hl1 hl2 => ?_⟩
    fin_cases l <;> simp_all
  · exact absurd rfl huv
  · obtain ⟨h1, h2, h3, h4⟩ := step_gen K b c hKb hKc 1 2 0 (by decide) p
      (pairT K a b c 1 2 p) hp (by simp [pairT, vieta]; ring) (by simp [pairT, vieta]; ring)
      (by simp [pairT, vieta])
    refine ⟨h1, h2, h3, fun l hl1 hl2 => ?_⟩
    fin_cases l <;> simp_all
  · obtain ⟨h1, h2, h3, h4⟩ := step_gen K c a hKc hKa 2 0 1 (by decide) p
      (pairT K a b c 2 0 p) hp (by simp [pairT, vieta]; ring) (by simp [pairT, vieta]; ring)
      (by simp [pairT, vieta])
    refine ⟨h1, h2, h3, fun l hl1 hl2 => ?_⟩
    fin_cases l <;> simp_all
  · obtain ⟨h1, h2, h3, h4⟩ := step_gen K c b hKc hKb 2 1 0 (by decide) p
      (pairT K a b c 2 1 p) hp (by simp [pairT, vieta]; ring) (by simp [pairT, vieta]; ring)
      (by simp [pairT, vieta])
    refine ⟨h1, h2, h3, fun l hl1 hl2 => ?_⟩
    fin_cases l <;> simp_all
  · exact absurd rfl huv

theorem iter_props (K a b c : ℤ) (hD : Dom K a b c) (u v : Fin 3) (huv : u ≠ v)
    (p : Fin 3 → ℤ) (hp : Inv u v p) (n : ℕ) :
    Inv u v ((pairT K a b c u v)^[n] p) ∧
      (∀ l, l ≠ u → l ≠ v → (pairT K a b c u v)^[n] p l = p l) ∧
      ((pairT K a b c u v)^[n] p u < (pairT K a b c u v)^[n + 1] p u) ∧
      ((pairT K a b c u v)^[n] p v < (pairT K a b c u v)^[n + 1] p v) := by
  induction n with
  | zero =>
    obtain ⟨h1, h2, h3, h4⟩ := pair_step K a b c hD u v huv p hp
    exact ⟨hp, fun l _ _ => rfl, h2, h3⟩
  | succ n ih =>
    obtain ⟨hi, hl, -, -⟩ := ih
    obtain ⟨g1, -, -, g4⟩ := pair_step K a b c hD u v huv _ hi
    have hi' : Inv u v ((pairT K a b c u v)^[n + 1] p) := by
      rw [Function.iterate_succ_apply']
      exact g1
    obtain ⟨-, h2, h3, -⟩ := pair_step K a b c hD u v huv _ hi'
    refine ⟨hi', fun l hl1 hl2 => ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', g4 l hl1 hl2, hl l hl1 hl2]
    · rw [Function.iterate_succ_apply' _ (n + 1)]
      exact h2
    · rw [Function.iterate_succ_apply' _ (n + 1)]
      exact h3

theorem iter_strictMono (K a b c : ℤ) (hD : Dom K a b c) (u v : Fin 3) (huv : u ≠ v)
    (p : Fin 3 → ℤ) (hp : Inv u v p) (w : Fin 3) (hw : w = u ∨ w = v) :
    StrictMono (fun n => (pairT K a b c u v)^[n] p w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨-, -, h3, h4⟩ := iter_props K a b c hD u v huv p hp n
  rcases hw with rfl | rfl
  · exact h3
  · exact h4

theorem iter_mk (K a b c : ℤ) (u v : Fin 3) (p : Fin 3 → ℤ) (n : ℕ) :
    mk K a b c ((pairT K a b c u v)^[n] p) = mk K a b c p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', mk_pairT, ih]

/-- A bijection of a finite set has a positive period. -/
theorem exists_period {α : Type*} [Finite α] (f : α → α) (hf : Function.Bijective f) :
    ∃ M : ℕ, 0 < M ∧ ∀ x, f^[M] x = x := by
  let e : Equiv.Perm α := Equiv.ofBijective f hf
  refine ⟨orderOf e, orderOf_pos e, fun x => ?_⟩
  have h1 : (e ^ orderOf e) x = x := by rw [pow_orderOf_eq_one]; rfl
  rw [Equiv.Perm.coe_pow] at h1
  exact h1

/-- Residues modulo `d` of the alternation return after a positive period. -/
theorem exists_period_mod (K a b c : ℤ) (u v : Fin 3) (d : ℕ) (hd : 0 < d) :
    ∃ M : ℕ, 0 < M ∧ ∀ (p : Fin 3 → ℤ) (n : ℕ) (i : Fin 3),
      (((pairT K a b c u v)^[M * n] p i : ℤ) : ZMod d) = ((p i : ℤ) : ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
  obtain ⟨M, hM, hper⟩ := exists_period (pairT (φ K) (φ a) (φ b) (φ c) u v)
    (pairT_bij (φ K) (φ a) (φ b) (φ c) u v)
  refine ⟨M, hM, fun p n i => ?_⟩
  have hsemi : Function.Semiconj (fun q : Fin 3 → ℤ => fun j => φ (q j))
      (pairT K a b c u v) (pairT (φ K) (φ a) (φ b) (φ c) u v) := by
    intro q
    exact pairT_map K a b c φ u v q
  have h1 := congrFun (hsemi.iterate_right (M * n) p) i
  have h2 : (pairT (φ K) (φ a) (φ b) (φ c) u v)^[M * n] = id := by
    rw [Function.iterate_mul]
    have : (pairT (φ K) (φ a) (φ b) (φ c) u v)^[M] = id := funext hper
    rw [this, Function.iterate_id]
  rw [h2] at h1
  exact h1

end SurfaceSpecializationDensity
