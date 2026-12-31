import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The left quotient of the three-block upper unipotent group

`Chart.p` models the additive projection to the compact quotient. Its kernel is
multiplicatively closed, but need not be an ideal. The central coordinate of
a left coset therefore requires a correction depending on a lift of the first
simple root. No multiplication is assumed on the additive quotient.
-/

noncomputable section

namespace LFInfra.RepAuto.ThreeBlock

open Matrix Set

/-- Coordinates in the order ((12,23),13). -/
abbrev Triple (R : Type*) := (R × R) × R

variable {R A : Type*} [CommRing R] [AddCommGroup A]

def mul (n m : Triple R) : Triple R :=
  ((n.1.1 + m.1.1, n.1.2 + m.1.2), n.2 + m.2 + n.1.1 * m.1.2)

theorem mul_assoc (l n m : Triple R) : mul (mul l n) m = mul l (mul n m) := by
  simp only [mul, Prod.mk.injEq]
  exact ⟨⟨add_assoc .., add_assoc ..⟩, by ring⟩

theorem mul_zero (n : Triple R) : mul n 0 = n := by simp [mul]

def unipotent (n : Triple R) : GL (Fin 3) R :=
  GeneralLinearGroup.mk'' !![1, n.1.1, n.2; 0, 1, n.1.2; 0, 0, 1]
    (by simp [det_fin_three])

theorem unipotent_mul (n m : Triple R) :
    unipotent (mul n m) = unipotent n * unipotent m := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [GeneralLinearGroup.coe_mul]
  change (!![1, _, _; 0, 1, _; 0, 0, 1] : Matrix (Fin 3) (Fin 3) R) i j =
    (!![1, _, _; 0, 1, _; 0, 0, 1] * !![1, _, _; 0, 1, _; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) R) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, mul, add_comm, add_left_comm, add_assoc]

theorem unipotent_injective : Function.Injective (unipotent (R := R)) := by
  intro n m h
  have e (i j : Fin 3) := congrArg (fun u : GL (Fin 3) R => (u.val i j)) h
  exact Prod.ext (Prod.ext (e 0 1) (e 1 2)) (e 0 2)

theorem unipotent_zero : unipotent (0 : Triple R) = 1 := by
  have h := unipotent_mul (0 : Triple R) 0
  rw [mul_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

def inverse (n : Triple R) : Triple R := ((-n.1.1, -n.1.2), n.1.1 * n.1.2 - n.2)

theorem unipotent_inv (n : Triple R) : (unipotent n)⁻¹ = unipotent (inverse n) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← unipotent_mul, ← unipotent_zero]
  congr 1
  apply Prod.ext
  · apply Prod.ext <;> simp [mul, inverse]
  · change n.2 + (n.1.1 * n.1.2 - n.2) + n.1.1 * -n.1.2 = 0
    ring

def upper (R : Type*) [CommRing R] : Subgroup (GL (Fin 3) R) where
  carrier := range unipotent
  one_mem' := ⟨0, unipotent_zero⟩
  mul_mem' := by
    rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
    exact ⟨mul n m, unipotent_mul n m⟩
  inv_mem' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨inverse n, (unipotent_inv n).symm⟩

/-- Right invariance on any open identity neighbourhood suffices, in particular
on any compact-open level subgroup. -/
theorem locallyConstant_of_right_fixed [TopologicalSpace R] [IsTopologicalRing R]
    {Y : Type*} {f : Triple R → Y} {K : Set (Triple R)}
    (ho : IsOpen K) (he : 0 ∈ K) (hK : ∀ n, ∀ k ∈ K, f (mul n k) = f n) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro n
  let d (m : Triple R) : Triple R :=
    ((m.1.1 - n.1.1, m.1.2 - n.1.2), m.2 - n.2 - n.1.1 * (m.1.2 - n.1.2))
  have hd : Continuous d := by unfold d; fun_prop
  refine ⟨d ⁻¹' K, ho.preimage hd, ?_, fun m hm => ?_⟩
  · have : d n = 0 := by simp [d, Prod.mk_zero_zero]
    exact show d n ∈ K by rwa [this]
  · have : mul n (d m) = m := by
      apply Prod.ext
      · apply Prod.ext <;> simp [mul, d]
      · dsimp [mul, d]; ring
    exact this ▸ hK n (d m) hm

/-- Additive projection and a possibly discontinuous choice of representatives. -/
structure Chart (R A : Type*) [CommRing R] [AddCommGroup A] where
  p : R →+ A
  mul_ker : ∀ {x y}, p x = 0 → p y = 0 → p (x * y) = 0
  s : A → R
  ps : ∀ a, p (s a) = a

namespace Chart

variable (C : Chart R A)

def lattice (l : Triple R) : Prop := C.p l.1.1 = 0 ∧ C.p l.1.2 = 0 ∧ C.p l.2 = 0

def rep (a : Triple A) : Triple R := ((C.s a.1.1, C.s a.1.2), C.s a.2)

def coord (n : Triple R) : Triple A :=
  ((C.p n.1.1, C.p n.1.2), C.p (n.2 - (n.1.1 - C.s (C.p n.1.1)) * n.1.2))

theorem coord_rep (a : Triple A) : C.coord (C.rep a) = a := by
  simp [coord, rep, C.ps]

theorem coord_mul {l : Triple R} (hl : C.lattice l) (n : Triple R) :
    C.coord (mul l n) = C.coord n := by
  obtain ⟨hu, hv, hw⟩ := hl
  simp only [coord, mul, map_add C.p l.1.1, map_add C.p l.1.2, hu, hv, zero_add]
  congr 1
  rw [show l.2 + n.2 + l.1.1 * n.1.2 -
      (l.1.1 + n.1.1 - C.s (C.p n.1.1)) * (l.1.2 + n.1.2) =
      n.2 - (n.1.1 - C.s (C.p n.1.1)) * n.1.2 +
      (l.2 - (l.1.1 + n.1.1 - C.s (C.p n.1.1)) * l.1.2) by ring]
  rw [map_add, map_sub C.p l.2, hw, C.mul_ker (x := l.1.1 + n.1.1 - C.s (C.p n.1.1))
    (by simp [hu, C.ps]) hv, sub_zero, add_zero]

/-- The coordinate fibers are exactly left orbits, including the central cocycle. -/
theorem coord_eq_iff (n m : Triple R) :
    C.coord n = C.coord m ↔ ∃ l, C.lattice l ∧ mul l n = m := by
  constructor
  · intro h
    let l : Triple R := ((m.1.1 - n.1.1, m.1.2 - n.1.2),
      m.2 - n.2 - (m.1.1 - n.1.1) * n.1.2)
    have hmul : mul l n = m := by
      apply Prod.ext
      · apply Prod.ext <;> simp [mul, l]
      · dsimp [mul, l]; ring
    have hx : C.p n.1.1 = C.p m.1.1 := congrArg (fun a => a.1.1) h
    have hy : C.p n.1.2 = C.p m.1.2 := congrArg (fun a => a.1.2) h
    have hu : C.p l.1.1 = 0 := by simp [l, hx]
    have hv : C.p l.1.2 = 0 := by simp [l, hy]
    refine ⟨l, ⟨hu, hv, ?_⟩, hmul⟩
    have h₀ := C.coord_mul (l := (l.1, 0)) ⟨hu, hv, map_zero _⟩ n
    have hz := congrArg Prod.snd (h₀.trans (h.trans (congrArg C.coord hmul.symm)))
    simp only [coord, mul, zero_add, map_sub, sub_left_inj, map_add, add_left_inj] at hz
    exact add_right_cancel (hz.symm.trans (zero_add _).symm)
  · rintro ⟨l, hl, rfl⟩
    exact (C.coord_mul hl n).symm

/-- The actual left-orbit space. It is not equipped with quotient group operations. -/
abbrev Space := Quotient (Setoid.ker C.coord)

def project (n : Triple R) : C.Space := Quotient.mk'' n

theorem project_eq_iff (n m : Triple R) :
    C.project n = C.project m ↔ ∃ l, C.lattice l ∧ mul l n = m :=
  (show C.project n = C.project m ↔ C.coord n = C.coord m from
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩).trans (C.coord_eq_iff n m)

/-- The subgroup N(ker p) in GL₃. -/
def rational : Subgroup (GL (Fin 3) R) where
  carrier := unipotent '' {l | C.lattice l}
  one_mem' := ⟨0, ⟨map_zero _, map_zero _, map_zero _⟩, unipotent_zero⟩
  mul_mem' := by
    rintro _ _ ⟨n, ⟨hn, hn', hn''⟩, rfl⟩ ⟨m, ⟨hm, hm', hm''⟩, rfl⟩
    refine ⟨mul n m, ?_, unipotent_mul n m⟩
    change C.lattice (mul n m)
    simp [lattice, mul, hn, hn', hn'', hm, hm', hm'', C.mul_ker hn hm']
  inv_mem' := by
    rintro _ ⟨n, ⟨hn, hn', hn''⟩, rfl⟩
    refine ⟨inverse n, ?_, (unipotent_inv n).symm⟩
    change C.lattice (inverse n)
    simp [lattice, inverse, hn, hn', hn'', C.mul_ker hn hn']

theorem rational_le : C.rational ≤ upper R := by
  rintro _ ⟨l, _, rfl⟩
  exact ⟨l, rfl⟩

theorem project_eq_iff_matrix (n m : Triple R) :
    C.project n = C.project m ↔ ∃ g ∈ C.rational, g * unipotent n = unipotent m := by
  rw [C.project_eq_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨unipotent l, ⟨l, hl, rfl⟩, (unipotent_mul _ _).symm⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l, hl, unipotent_injective ((unipotent_mul _ _).trans h)⟩

def frame (a : Triple A) : C.Space := C.project (C.rep a)

theorem frame_coord (n : Triple R) : C.frame (C.coord n) = C.project n :=
  Quotient.sound (C.coord_rep _)

def translate (g : Triple R) : C.Space → C.Space := Quotient.map (fun n => mul n g) <| by
  intro n m h
  obtain ⟨l, hl, rfl⟩ := (C.coord_eq_iff n m).mp h
  exact (C.coord_eq_iff _ _).mpr ⟨l, hl, (mul_assoc ..).symm⟩

variable {Y : Type*} {f : Triple R → Y}

def LeftInvariant (f : Triple R → Y) : Prop := ∀ l, C.lattice l → ∀ n, f (mul l n) = f n

def descend (hf : C.LeftInvariant f) : C.Space → Y := Quotient.lift f <| by
  intro n m h
  obtain ⟨l, hl, rfl⟩ := (C.coord_eq_iff n m).mp h
  exact (hf l hl n).symm

theorem descend_project (hf : C.LeftInvariant f) (n : Triple R) :
    C.descend hf (C.project n) = f n := rfl

theorem compact_space [TopologicalSpace R] {S : Set R} (hS : IsCompact S)
    (hs : ∀ a, ∃ x ∈ S, C.p x = a) : CompactSpace C.Space := by
  have h : C.project '' ((S ×ˢ S) ×ˢ S) = univ := by
    apply eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | _ n =>
      obtain ⟨x, hx, h₁⟩ := hs (C.p n.1.1)
      obtain ⟨y, hy, h₂⟩ := hs (C.p n.1.2)
      obtain ⟨z, hz, h₃⟩ := hs (C.p (n.2 + (x - n.1.1) * n.1.2))
      refine ⟨((x, y), z), ⟨⟨hx, hy⟩, hz⟩, Eq.symm ((C.project_eq_iff n _).mpr ?_)⟩
      refine ⟨((x - n.1.1, y - n.1.2), z - (n.2 + (x - n.1.1) * n.1.2)), ?_, ?_⟩
      · simp only [lattice, map_sub, h₁, h₂, h₃, sub_self, and_self]
      · simp only [mul, sub_add_cancel, Prod.mk.injEq]
        exact ⟨trivial, by ring⟩
  exact ⟨h ▸ ((hS.prod hS).prod hS).image (show Continuous C.project from
    continuous_quotient_mk')⟩

/-- Compactness follows from that of the additive quotient, without any
boundedness or continuity requirement on the chosen section. -/
theorem compact_of_open [TopologicalSpace R] [WeaklyLocallyCompactSpace R]
    [TopologicalSpace A] [CompactSpace A] (hp : IsOpenMap C.p) : CompactSpace C.Space := by
  obtain ⟨K, hK⟩ := Classical.skolem.mp (fun a => exists_compact_mem_nhds (C.s a))
  let U (a : A) := C.p '' interior (K a)
  have cover : univ ⊆ ⋃ a, U a := fun a _ =>
    mem_iUnion.mpr ⟨a, C.s a, mem_interior_iff_mem_nhds.mpr (hK a).2, C.ps a⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun _ => hp _ isOpen_interior) cover
  apply C.compact_space (S := ⋃ a : t, K a) (isCompact_iUnion fun a => (hK a).1)
  intro b
  obtain ⟨a, ha, x, hx, h⟩ := mem_iUnion₂.mp (ht (mem_univ b))
  exact ⟨x, mem_iUnion.mpr ⟨⟨a, ha⟩, interior_subset hx⟩, h⟩

end Chart
end LFInfra.RepAuto.ThreeBlock
