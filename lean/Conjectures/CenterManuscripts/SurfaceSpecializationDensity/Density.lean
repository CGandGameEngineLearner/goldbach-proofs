import Mathlib
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.Orbit

/-!
# Density of integer points at one specialization

`SpecData Zp` packages what the proof of manuscript Thm densefibres24 uses at one
specialization: the surface `Zp` is the image of the Markov type cubic under a
polynomial map `ψ` with inverse `Φ`, integrality of `ψ` on integer points depends
only on residues modulo `d`, and there is a positive integer point with integral
image. `density` shows that integer points of `Zp` are Zariski dense in its
rational points.
-/

namespace SurfaceSpecializationDensity

open MvPolynomial

/-- Integer points whose image under `ψ` is integral. -/
def IntPre (ψ : Fin 3 → MvPolynomial (Fin 3) ℚ) (q : Fin 3 → ℤ) : Prop :=
  ∃ p : Fin 3 → ℤ, (fun i => eval (fun j => (q j : ℚ)) (ψ i)) = fun i => (p i : ℚ)

/-- Data at one specialization. -/
structure SpecData (Zp : (Fin 3 → ℚ) → Prop) where
  K : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  κ : ℤ
  dom : Dom K a b c
  ψ : Fin 3 → MvPolynomial (Fin 3) ℚ
  Φ : (Fin 3 → ℚ) → (Fin 3 → ℚ)
  hΦ : ∀ p, Zp p → mk (K : ℚ) a b c (Φ p) = κ ∧ (fun i => eval (Φ p) (ψ i)) = p
  hψ : ∀ q, mk (K : ℚ) a b c q = κ → Zp (fun i => eval q (ψ i))
  d : ℕ
  hd : 0 < d
  per : ∀ q q' : Fin 3 → ℤ, (∀ i, ((q i : ℤ) : ZMod d) = ((q' i : ℤ) : ZMod d)) →
    IntPre ψ q → IntPre ψ q'
  q0 : Fin 3 → ℤ
  pos : ∀ i, 1 ≤ q0 i
  on : mk K a b c q0 = κ
  int0 : IntPre ψ q0

theorem eval_bind (ψ : Fin 3 → MvPolynomial (Fin 3) ℚ) (g : MvPolynomial (Fin 3) ℚ)
    (q : Fin 3 → ℚ) : eval q (bind₁ ψ g) = eval (fun i => eval q (ψ i)) g := by
  rw [show (eval q : MvPolynomial (Fin 3) ℚ →+* ℚ) = eval₂Hom (RingHom.id ℚ) q from rfl,
    eval₂Hom_bind₁]
  rfl

theorem mk_cast (K a b c : ℤ) (q : Fin 3 → ℤ) :
    ((mk K a b c q : ℤ) : ℚ) = mk (K : ℚ) a b c (fun i => (q i : ℚ)) := by
  simp [mk]

/-- Choosing which coordinate of a pair moves first. -/
theorem choose_pair (q : Fin 3 → ℤ) (hq : ∀ i, 1 ≤ q i) (i j : Fin 3) (hij : i ≠ j) :
    ∃ u v : Fin 3, u ≠ v ∧ ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) ∧ Inv u v q := by
  rcases le_total (q i) (q j) with h | h
  · exact ⟨i, j, hij, Or.inl ⟨rfl, rfl⟩, hq, h⟩
  · exact ⟨j, i, hij.symm, Or.inr ⟨rfl, rfl⟩, hq, h⟩

/-- One alternation block: infinitely many values in coordinate `j`, the third
coordinate fixed, the cubic and integrality preserved. -/
theorem block {Zp : (Fin 3 → ℚ) → Prop} (S : SpecData Zp) (q : Fin 3 → ℤ)
    (hq : ∀ i, 1 ≤ q i) (hon : mk S.K S.a S.b S.c q = S.κ) (hint : IntPre S.ψ q)
    (i j l : Fin 3) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    ∃ f : ℕ → (Fin 3 → ℤ), StrictMono (fun n => f n j) ∧ ∀ n,
      (∀ k, 1 ≤ f n k) ∧ f n l = q l ∧ mk S.K S.a S.b S.c (f n) = S.κ ∧ IntPre S.ψ (f n) := by
  obtain ⟨u, v, huv, hc, hinv⟩ := choose_pair q hq i j hij
  obtain ⟨M, hM, hper⟩ := exists_period_mod S.K S.a S.b S.c u v S.d S.hd
  have hj : j = u ∨ j = v := by
    rcases hc with ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  have hlu : l ≠ u ∧ l ≠ v := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨hli, hlj⟩
    · rw [h1, h2]; exact ⟨hlj, hli⟩
  refine ⟨fun n => (pairT S.K S.a S.b S.c u v)^[M * n] q, ?_, fun n => ?_⟩
  · have hsm := iter_strictMono S.K S.a S.b S.c S.dom u v huv q hinv j hj
    exact hsm.comp (fun x y hxy => Nat.mul_lt_mul_of_pos_left hxy hM)
  · obtain ⟨h1, h2, -, -⟩ := iter_props S.K S.a S.b S.c S.dom u v huv q hinv (M * n)
    refine ⟨h1.1, h2 l hlu.1 hlu.2, ?_, ?_⟩
    · rw [iter_mk]; exact hon
    · exact S.per q _ (fun k => (hper q n k).symm) hint

theorem density {Zp : (Fin 3 → ℚ) → Prop} (S : SpecData Zp) (g : MvPolynomial (Fin 3) ℚ)
    (hg : ∀ p : Fin 3 → ℤ, Zp (fun i => (p i : ℚ)) → eval (fun i => (p i : ℚ)) g = 0) :
    ∀ p, Zp p → eval p g = 0 := by
  set gt := bind₁ S.ψ g with hgt
  let Dset : Set (Fin 3 → ℚ) := {x | ∃ q : Fin 3 → ℤ, x = (fun i => (q i : ℚ)) ∧
    mk S.K S.a S.b S.c q = S.κ ∧ IntPre S.ψ q}
  have hD : ∀ x ∈ Dset, mk (S.K : ℚ) S.a S.b S.c x = S.κ ∧ eval x gt = 0 := by
    rintro x ⟨q, rfl, hq, ⟨p, hp⟩⟩
    refine ⟨by rw [← mk_cast, hq], ?_⟩
    rw [hgt, eval_bind, hp]
    apply hg
    rw [← hp]
    apply S.hψ
    rw [← mk_cast, hq]
  -- first block: coordinate 2 moves, coordinate 1 fixed
  obtain ⟨f1, hf1, hf1p⟩ := block S S.q0 S.pos S.on S.int0 0 2 1 (by decide) (by decide) (by decide)
  have hYinf : (Set.range (fun n => ((f1 n 2 : ℤ) : ℚ))).Infinite := by
    apply Set.infinite_range_of_injective
    intro x y hxy
    simp only [Int.cast_inj] at hxy
    exact hf1.injective hxy
  have hall := markov_dense gt (S.K : ℚ) S.a S.b S.c S.κ Dset hD _ hYinf (by
    rintro y ⟨n, rfl⟩
    obtain ⟨hp1, -, hp3, hp4⟩ := hf1p n
    -- second block: coordinate 1 moves, coordinate 2 fixed
    obtain ⟨f2, hf2, hf2p⟩ := block S (f1 n) hp1 hp3 hp4 0 1 2 (by decide) (by decide) (by decide)
    have hinf : (Set.range (fun m => ((f2 m 1 : ℤ) : ℚ))).Infinite := by
      apply Set.infinite_range_of_injective
      intro x y hxy
      simp only [Int.cast_inj] at hxy
      exact hf2.injective hxy
    apply hinf.mono
    rintro x ⟨m, rfl⟩
    obtain ⟨-, hq2, hq3, hq4⟩ := hf2p m
    refine ⟨fun i => ((f2 m i : ℤ) : ℚ), ⟨f2 m, rfl, hq3, hq4⟩, rfl, ?_⟩
    simp only [hq2])
  intro p hp
  obtain ⟨h1, h2⟩ := S.hΦ p hp
  have := hall (S.Φ p) h1
  rw [hgt, eval_bind, h2] at this
  exact this

end SurfaceSpecializationDensity
