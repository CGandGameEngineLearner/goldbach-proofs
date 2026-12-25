import Mathlib
import Conjectures.CenterManuscripts.ModelNodalSectionDescent
import Conjectures.CenterManuscripts.ModelGenericSingularLifts
import Conjectures.CenterManuscripts.ModelProjectionHilbertFunction
import Conjectures.CenterManuscripts.ModelFibreDefect

open Module
namespace PlaneMatch


lemma rank_gap {n k d : ℕ} (hn : 3 ≤ n) (hk : n ≤ k)
    (e : d + (k + 2 - n).choose 2 = (k+2).choose 2) :
    d + n * (n-3) / 2 = k*n := by
  have twice (a : ℕ) : 2 * a.choose 2 = a * (a-1) := by
    change Nat.factorial 2 * a.choose 2 = _
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ, mul_comm]
  have h := congrArg (2 * ·) e
  rw [mul_add, twice, twice] at h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  have key : 2*d + (3+b)*(3+b-3) = 2*((3+b+a)*(3+b)) := by
    rw [show 3+b+a+2-(3+b)=a+2 by omega, show a+2-1=a+1 by omega,
      show 3+b+a+2-1=3+b+a+1 by omega] at h
    rw [show 3+b-3=b by omega]
    nlinarith only [h]
  omega

variable {K : Type*} [Field K] {Y : Set (K × K)}

def plane (f : Y → K × K) (k : ℕ) : Submodule K (Y → K) :=
  Submodule.span K {h | ∃ p : MvPolynomial (Fin 2) K, p.totalDegree ≤ k ∧
    ∀ u, h u = MvPolynomial.aeval ![(f u).1,(f u).2] p}

theorem plane_factors {f : Y → K × K} {k : ℕ} {h : Y → K}
    (hh : h ∈ plane f k) {x y : Y} (he : f x = f y) : h x = h y := by
  induction hh using Submodule.span_induction with
  | mem h mem =>
    obtain ⟨p, _, e⟩ := mem
    rw [e x, e y, he]
  | zero => rfl
  | add p q _ _ hp hq => simp [hp, hq]
  | smul a p _ hp => simp [hp]

end PlaneMatch

theorem PlaneMatch.exact_criterion : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; ∀ l, one l → (∃ u, bad l u) → ¬ marked l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧ ∀ k : ℕ, 1 ≤ k → Module.finrank K (Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : V => ∏ i : Fin k, s (j i) u))) = k * n) → let m := n + n; let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ g : MvPolynomial (Fin 2) R, ((MvPolynomial.map (algebraMap R F) g).totalDegree = n ∧ ∀ (x : Fin m → ℚ) (u : V), let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; MvPolynomial.aeval ![y,z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) → let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)); let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; let evalL := fun (a : A) (u : L × L) => MvPolynomial.aeval ![u.1,u.2] (poly a); let Y := {u : L × L | evalL l u = 0 ∧ evalL D u ≠ 0}; let t := fun (i : Fin n) (u : L × L) => evalL (r i) u / evalL D u; let c := fun j : Fin m => algebraMap F L (algebraMap R F (MvPolynomial.X j)); let f := fun u : L × L => (∑ i : Fin n, c (Fin.castAdd n i) * t i u, ∑ i : Fin n, c (Fin.natAdd n i) * t i u); let S := Submodule.span L (insert (1 : Y → L) (insert (fun u : Y => u.val.1) (insert (fun u : Y => u.val.2) (Set.range (fun i : Fin n => fun u : Y => t i u.val))))); let P := fun k : ℕ => Submodule.span L {h : Y → L | ∃ p : MvPolynomial (Fin 2) L, p.totalDegree ≤ k ∧ ∀ u : Y, h u = MvPolynomial.aeval ![(f u.val).1,(f u.val).2] p}; let d := n * (n - 3) / 2; let k := max n (2 * d + 1);
  W.Finite ∧ W.ncard ≤ d ∧
    (W.ncard = d ↔ ∀ h ∈ S^k, (∀ w ∈ W, ∃ a b : Y, a ≠ b ∧ f a.val = w ∧ f b.val = w ∧ h a = h b) → h ∈ P k) ∧
    (W.ncard = d → ∀ x y : Y, x ≠ y → f x.val = f y.val →
      f x.val ∈ W ∧ ∀ z : Y, f z.val = f x.val → z = x ∨ z = y)) := by
  intro poly Z absq high K par one bad M ev U act iso marked l hl hb hn n A D r V s hs
    m R F g hg T L W evalL Y t c f S P d k
  have hk : n ≤ k := le_max_left _ _
  have big : 2 * d + 1 ≤ k := le_max_right _ _
  obtain ⟨fin, rk, sub, dim, h3⟩ :=
    Conjectures.CenterManuscripts.ModelProjectionHilbertFunction l hl hb hn D r hs g hg k hk
  have gap : finrank L (P k) + d = finrank L ↥(S^k) :=
    (PlaneMatch.rank_gap h3 hk dim).trans rk.symm
  have unit : 1 ∈ S := Submodule.subset_span (Set.mem_insert _ _)
  have sep : ∀ x y : Y, x ≠ y → ∃ h ∈ S, h x ≠ h y := by
    intro x y h
    have fst : (fun u : Y => u.val.1) ∈ S :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have snd : (fun u : Y => u.val.2) ∈ S :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    by_cases e : x.val.1 = y.val.1
    · exact ⟨_, snd, fun h' => h (Subtype.ext (Prod.ext e h'))⟩
    · exact ⟨_, fst, e⟩
  apply Conjectures.CenterManuscripts.ModelFibreDefect L Y (L × L)
    (fun x => f x.val) S (P k) k d W big unit sep fin sub gap
  · exact fun _ hh _ _ eq => PlaneMatch.plane_factors (f := fun x => f x.val) hh eq
  · intro w hw
    obtain ⟨a, ha, b, hb', ne, fa, fb⟩ :=
      Conjectures.CenterManuscripts.ModelGenericSingularLifts l hl hb hn D r hs g hg w hw
    exact ⟨⟨a,ha⟩,⟨b,hb'⟩,fun e => ne (congrArg Subtype.val e),fa,fb⟩

theorem Conjectures.CenterManuscripts.ModelGenericNodeCount : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; ∀ l, one l → (∃ u, bad l u) → ¬ marked l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧ ∀ k : ℕ, 1 ≤ k → Module.finrank K (Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : V => ∏ i : Fin k, s (j i) u))) = k * n) → let m := n + n; let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ g : MvPolynomial (Fin 2) R, ((MvPolynomial.map (algebraMap R F) g).totalDegree = n ∧ ∀ (x : Fin m → ℚ) (u : V), let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; MvPolynomial.aeval ![y,z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) → let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)); let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; W.Finite ∧ W.ncard = n * (n - 3) / 2) := by
  intro poly Z absq high K par one bad M ev U act iso marked l hl hb hn n A D r V s hs
    m R F g hg T L W
  obtain ⟨hfin, _, iffcount, _⟩ := PlaneMatch.exact_criterion l hl hb hn D r hs g hg
  exact ⟨hfin, iffcount.mpr (Conjectures.CenterManuscripts.ModelNodalSectionDescent
    l hl hb hn D r hs g hg _ (le_max_left _ _))⟩
