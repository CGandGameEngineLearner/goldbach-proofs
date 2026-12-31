
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondInduction
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetIwahori

/-! Local sections on P H and the contragredient of normalized induction.
The projection to the Levi only needs to be continuous at the identity,
in the sense of open subgroup bases. -/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.Casselman
open Jacquet Representation
open scoped ComplexConjugate

variable {G M V W : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {p : Parabolic G M} {ρ : Representation ℂ M V} {σ : Representation ℂ M W}

structure LeviSplit (p : Parabolic G M) where
  π : p.P →* M
  radical : ∀ u : p.U, π u = 1
  section_m : ∀ m, π (p.m m) = m
  decompose : ∀ b : p.P, ∃ u : p.U, b = u.val * p.m (π b)
  small : ∀ H : OpenSubgroup M, ∃ U : OpenSubgroup G, ∀ b : p.P, (b : G) ∈ U → π b ∈ H

namespace LeviSplit
variable (E : LeviSplit p)

/-- Value on P prescribed by a vector at the identity. -/
def inflate (ρ : Representation ℂ M V) (b : p.P) (v : V) :=
  (p.d (E.π b) : ℂ)⁻¹ • ρ (E.π b) v

theorem inflate_one (v : V) : E.inflate ρ 1 v = v := by
  simp [inflate]

theorem inflate_mul (b c : p.P) (v : V) :
    E.inflate ρ (b*c) v = E.inflate ρ b (E.inflate ρ c v) := by
  simp only [inflate, map_mul, Units.val_mul, mul_inv, mul_apply_eq_comp, map_smul, smul_smul]

def patch (p : Parabolic G M) (H : OpenSubgroup G) (x : G) : Prop :=
  ∃ b : p.P, ∃ k ∈ H, x = (b : G) * k

open Classical in
def cell (ρ : Representation ℂ M V) (v : V) (H : OpenSubgroup G) (x : G) : V :=
  if h : patch p H x then E.inflate ρ h.choose v else 0

variable {v : V} {H : OpenSubgroup G}
  (ok : ∀ b : p.P, (b : G) ∈ H → E.inflate ρ b v = v)

include ok in
theorem on_patch (b : p.P) {k : G} (hk : k ∈ H) :
    E.cell ρ v H ((b : G) * k) = E.inflate ρ b v := by
  have h : patch p H ((b : G) * k) := ⟨b,k,hk,rfl⟩
  rw [cell, dite_eq_left h]
  obtain ⟨l,hl,e⟩ := h.choose_spec
  have h' : ((↑(b⁻¹ * h.choose) : G)) ∈ H := by
    have he : (b : G)⁻¹ * h.choose = k * l⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e, inv_mul_cancel_left]
    rw [Subgroup.coe_mul, Subgroup.coe_inv, he]
    exact H.mul_mem hk (H.inv_mem hl)
  calc
    _ = E.inflate ρ (b * (b⁻¹ * h.choose)) v := by rw [mul_inv_cancel_left]
    _ = _ := by rw [inflate_mul, ok _ h']

include ok in
theorem equivariant (b : p.P) (x : G) :
    E.cell ρ v H (b * x) = E.inflate ρ b (E.cell ρ v H x) := by
  by_cases hx : patch p H x
  · obtain ⟨c,k,hk,rfl⟩ := hx
    rw [← mul_assoc, ← Subgroup.coe_mul, E.on_patch ok _ hk, E.on_patch ok _ hk, inflate_mul]
  have hy : ¬ patch p H (b * x) := by
    rintro ⟨c,k,hk,e⟩
    exact hx ⟨b⁻¹ * c,k,hk,by rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc,
      ← e, inv_mul_cancel_left]⟩
  rw [cell, dite_eq_right hy, cell, dite_eq_right hx]
  simp [inflate]

include ok in
theorem invariant (x k : G) (hk : k ∈ H) : E.cell ρ v H (x*k) = E.cell ρ v H x := by
  by_cases hx : patch p H x
  · obtain ⟨c,l,hl,rfl⟩ := hx
    rw [mul_assoc, E.on_patch ok _ (H.mul_mem hl hk), E.on_patch ok _ hl]
  have hy : ¬ patch p H (x * k) := by
    rintro ⟨c,l,hl,e⟩
    exact hx ⟨c,l*k⁻¹,H.mul_mem hl (H.inv_mem hk),
      by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
  rw [cell, dite_eq_right hy, cell, dite_eq_right hx]

variable [IsTopologicalGroup G]

def sectionOf (ok : ∀ b : p.P, (b : G) ∈ H → E.inflate ρ b v = v) : p.sections ρ :=
  ⟨E.cell ρ v H, by
    refine ⟨fun u g => ?_, fun m g => ?_, fun h => ?_⟩
    · rw [E.equivariant ok]
      simp [inflate, E.radical]
    · rw [E.equivariant ok, inflate, E.section_m]
    let c := (MulAut.conj h⁻¹).toMonoidHom
    have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
    refine ⟨OpenSubgroup.comap c hc H,fun k hk g => ?_⟩
    have e : g*k*h = g*h*c k := by
      change _ = g*h*(h⁻¹*k*(h⁻¹)⁻¹)
      rw [inv_inv, ← mul_assoc, mul_assoc g h, mul_inv_cancel_left]
    rw [e, E.invariant ok _ _ hk]⟩

variable (μ : p.FlagIntegral) (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)

def form (v : p.sections ρ) (w : p.sections σ) : ℂ :=
  μ.I (fun g => B (v.val g) (w.val g))

omit [TopologicalSpace M] [IsTopologicalGroup G] in
theorem translates (F : p.sections ρ) :
    ∃ U : OpenSubgroup G, ∀ k ∈ U, ∀ g, F.val (g*k) = F.val g := by
  obtain ⟨U,hU⟩ := p.smooth_i ρ F
  exact ⟨U, fun k hk g => congrArg (fun r : p.sections ρ => r.val g) (hU k hk)⟩

variable (binv : ∀ m x y, B (ρ m x) (σ m y) = B x y)
  (sep : ∀ x, (∀ y, B x y = 0) → x = 0) (sm : Smooth σ) (d : LeviTopology p)

omit [TopologicalSpace M] [IsTopologicalGroup G] in
include binv in
theorem translate_form (a : G) (v : p.sections ρ) (w : p.sections σ) :
    form μ B (p.i ρ a v) (p.i σ a w) = form μ B v w := by
  apply μ.invariant (fun g => B (v.val g) (w.val g))
  · intro u g
    simp only [v.property.1, w.property.1]
  · intro m g
    simp only [v.property.2.1, w.property.2.1, map_smul, LinearMap.smul_apply,
      binv, smul_eq_mul, sq, mul_assoc]
  obtain ⟨H,hH⟩ := translates v
  obtain ⟨J,hJ⟩ := translates w
  exact ⟨H ⊓ J, fun k hk g => congrArg₂ (fun a b => B a b) (hH k hk.1 g) (hJ k hk.2 g)⟩

include E binv sm d in
theorem test (v : p.sections ρ) (y : W)
    (hv : ∀ w : p.sections σ, form μ B v w = 0) :
    B (v.val 1) y = 0 := by
  obtain ⟨U,hU⟩ := translates v
  obtain ⟨J,hJ⟩ := sm y
  obtain ⟨D,hD⟩ := d.unramified
  obtain ⟨H,hH⟩ := E.small (D ⊓ J)
  let R := H ⊓ U
  have hy : ∀ b : p.P, (b : G) ∈ R → E.inflate σ b y = y := by
    intro b hb
    rw [inflate, hD _ (hH b hb.1).1, hJ _ (hH b hb.1).2, Units.val_one, inv_one, one_smul]
  have ht : ∀ b : p.P, (b : G) ∈ R → E.inflate (line 1) b 1 = 1 := by
    intro b hb
    simp [inflate, hD _ (hH b hb.1).1, line_apply]
  let t := E.sectionOf ht
  have ht1 : t.val 1 = 1 := by
    simpa [inflate, t, sectionOf, line_apply] using E.on_patch ht 1 (R.one_mem)
  have hi : μ.I (fun g => t.val g * conj (t.val g)) ≠ 0 := by
    intro h
    have h' := μ.faithful t.val t.property.1 (Parabolic.abs_density t (by simp) μ)
      (translates t) h 1
    exact one_ne_zero (ht1.symm.trans h')
  have key : (fun g => B (v.val g) ((E.sectionOf hy).val g)) =
      B (v.val 1) y • (fun g => t.val g * conj (t.val g)) := by
    funext x
    change B (v.val x) (E.cell σ y R x) = B (v.val 1) y *
      (E.cell (line 1) 1 R x * conj (E.cell (line 1) 1 R x))
    by_cases hx : patch p R x
    · obtain ⟨b,k,hk,rfl⟩ := hx
      have he : v.val (b*k) = E.inflate ρ b (v.val 1) := by
        obtain ⟨u,hu⟩ := E.decompose b
        have ek : v.val k = v.val 1 := by simpa using hU k hk.2 1
        unfold inflate
        conv_lhs => rw [hu, Subgroup.coe_mul, mul_assoc, v.property.1, v.property.2.1, ek]
      rw [he, E.on_patch hy _ hk, E.on_patch ht _ hk]
      simp [inflate, line_apply, μ.real_d, binv, mul_comm, mul_left_comm]
    · rw [cell, dite_eq_right hx, cell, dite_eq_right hx]
      simp
  have zero := hv (E.sectionOf hy)
  unfold form at zero
  rw [key, map_smul, smul_eq_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_right hi

include E binv sm sep d in
theorem separate (v : p.sections ρ) (hv : ∀ w : p.sections σ, form μ B v w = 0) :
    v = 0 := by
  refine Subtype.ext (funext fun x => sep _ (fun y => ?_))
  have h (w : p.sections σ) : form μ B (p.i ρ x v) w = 0 := by
    rw [← translate_form μ B binv x⁻¹, (p.i ρ).inv_self_apply]
    apply hv
  simpa only [p.i_apply, one_mul] using E.test μ B binv sm d (p.i ρ x v) y h

variable [IsTopologicalGroup M]

include d in
theorem admissible (hm : Pair.HasCompactOpen M) (fin : p.FiniteFlags) (a : Admissible ρ) :
    Admissible (p.i ρ) := by
  intro H hc
  obtain ⟨S,hs⟩ := fin H hc
  obtain ⟨K,hK⟩ := hm
  obtain ⟨U,hU⟩ := d.unramified
  let c (s : S) := (MulAut.conj (s : G)⁻¹).toMonoidHom.comp (p.P.subtype.comp p.m)
  have cc (s : S) : Continuous (c s) :=
    (continuous_const.mul (continuous_subtype_val.comp d.cont)).mul continuous_const
  let J (s : S) := K ⊓ (U ⊓ OpenSubgroup.comap (c s) (cc s) H)
  have small (s : S) (v : fixed (p.i ρ) H) : v.val.val s ∈ fixed ρ (J s) := by
    apply (mem_fixed _ _).mpr
    intro m hm
    have e : (s : G) * c s m = (p.m m : G) * s := by
      change _ * ((s : G)⁻¹ * (p.m m : G) * ((s : G)⁻¹)⁻¹) = _
      rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]
    have he : v.val.val (s * c s m) = v.val.val s :=
      congrArg (fun r : p.sections ρ => r.val s) ((mem_fixed _ _).mp v.property _ hm.2.2)
    rwa [e, v.val.property.2.1, hU _ hm.2.1, Units.val_one, inv_one, one_smul] at he
  have fd (s : S) : FiniteDimensional ℂ (fixed ρ (J s)) :=
    a _ (hK.inter_right (U ⊓ OpenSubgroup.comap (c s) (cc s) H).isClosed)
  let t : fixed (p.i ρ) H →ₗ[ℂ] ((s : S) → fixed ρ (J s)) :=
    { toFun := fun v s => ⟨v.val.val s,small s v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective t ?_
  intro f g he
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨u,m,s,hs',k,hk,rfl⟩ := hs x
  have eq (v : fixed (p.i ρ) H) : v.val.val (s*k) = v.val.val s :=
    congrArg (fun r : p.sections ρ => r.val s) ((mem_fixed _ _).mp v.property k hk)
  have e : f.val.val s = g.val.val s := congrArg Subtype.val (congrFun he ⟨s,hs'⟩)
  rw [f.val.property.1, g.val.property.1, f.val.property.2.1, g.val.property.2.1, eq, eq, e]

def inducedPair (d : LeviTopology p) (hm : Pair.HasCompactOpen M)
    (fin : p.FiniteFlags) (A : Pair ρ σ) : Pair (p.i ρ) (p.i σ) where
  B := LinearMap.mk₂ ℂ (fun v w => μ.I (fun g => A.B (v.val g) (w.val g)))
    (fun v w y => by rw [← map_add]; congr 1; funext g; simp)
    (fun c v y => by rw [← map_smul]; congr 1; funext g; simp)
    (fun v w y => by rw [← map_add]; congr 1; funext g; simp)
    (fun c v w => by rw [← map_smul]; congr 1; funext g; simp)
  left := E.separate μ A.B A.inv A.left A.sd d
  right := E.separate μ A.B.flip (fun m x y => A.inv m y x) A.right A.sv d
  inv := translate_form μ A.B A.inv
  sv := p.smooth_i _
  sd := p.smooth_i _
  adm := admissible d hm fin A.adm

end LeviSplit

/-- Admissible Bernstein second adjunction from group and flag-variety
data, with no induction pairing, Jacquet pairing or Hom equivalence as input. -/
def bernstein [IsTopologicalGroup G] [IsTopologicalGroup M]
    {op : Parabolic G M} {L : Levels G} {z : p.P} {t : op.P}
    (I : Iwahori p op L z t) (E : LeviSplit p) (μ : p.FlagIntegral)
    (hm : Pair.HasCompactOpen M) (fin : p.FiniteFlags)
    {π : Representation ℂ G V} {τ : Representation ℂ M W}
    (sπ : Smooth π) (aπ : Admissible π) (sτ : Smooth τ) (aτ : Admissible τ) :
    (p.i τ).IntertwiningMap π ≃ₗ[ℂ] τ.IntertwiningMap (op.r π) :=
  I.second hm sπ aπ sτ aτ (E.inducedPair μ I.left hm fin (Pair.evaluationPair hm sτ aτ))

end LanglandsAutomorphic.TateAndAdjoint.Casselman

