
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.JacquetStabilization

/-! # Casselman's pairing for opposite Jacquet modules
The pairing at finite level is the original pairing on the fixed spaces.
Symmetric contraction supplies the two towers, and centrality and the
reciprocal modular characters imply equivariance after normalization.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.Casselman
open Jacquet Representation

variable {G M V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {p op : Parabolic G M} {L : Levels G} {z : p.P} {t : op.P}

/-- Opposite positive directions on the same levels, with common Levi. -/
structure Opposite (p op : Parabolic G M) (L : Levels G) (z : p.P) (t : op.P) : Prop where
  pos : Positive p L z
  neg : Positive op L t
  inverse : (t : G) = (z : G)⁻¹
  common : ∀ m, (op.m m : G) = (p.m m : G)
  modulus : ∀ m, p.d m * op.d m = 1

namespace Pair
variable (A : Pair ρ σ)

theorem project_left (L : Levels G) (i : ℕ) (x : V) (y : W) (hy : y ∈ fixed σ (L.K i)) :
    A.B (projector L A.sv i x) y = A.B x y :=
  project_const A.sv (K := (L.K i).toSubgroup) (L.compact i) (A.B.flip y) x _
    (fun g hg => (A.move g x y).trans (by rw [(mem_fixed _ _).mp hy _ ((L.K i).inv_mem hg)]))

theorem project_right (L : Levels G) (i : ℕ) (x : V) (y : W) (hx : x ∈ fixed ρ (L.K i)) :
    A.B x (projector L A.sd i y) = A.B x y :=
  project_const A.sd (K := (L.K i).toSubgroup) (L.compact i) (A.B x) y _
    (fun g hg => by simpa only [(mem_fixed _ _).mp hx g hg] using A.inv g x y)

end Pair

namespace Opposite

variable (D : Opposite p op L z t) (A : Pair ρ σ) (a : Admissible σ)

/-- Compression for the two Jacquet quotients of an admissible dual pair. -/
def compression : Compression (D.pos.tower A.sv A.adm) (D.neg.tower A.sd a) where
  B := A.B
  left i n x y hx hy := by
    change A.B ((compressed L A.sv z i ^ n) x) y = A.B ((ρ (z : G) ^ n) x) y
    rw [D.pos.power A.sv i n x hx, A.project_left L i _ _ hy, map_pow]
  right i n x y hx hy := by
    change A.B x ((compressed L A.sd t i ^ n) y) = A.B ((ρ (z : G) ^ n) x) y
    rw [D.neg.power A.sd i n y hy, A.project_right L i _ _ hx, ← map_pow, A.move,
      D.inverse, inv_pow]
  sepL i x hx he := A.left x fun y => by
    rw [← A.project_right L i x y hx]
    exact he _ (proj_mem L A.sd i y)
  sepR i y hy he := A.right y fun x => by
    rw [← A.project_left L i x y hy]
    exact he _ (proj_mem L A.sv i x)

theorem invariant (m : M) (j : Coinvariants (p.rad ρ)) (l : Coinvariants (op.rad σ)) :
    (D.compression A a).pair (p.r ρ m j) (op.r σ m l) = (D.compression A a).pair j l := by
  let f : Module.End ℂ V := (p.d m : ℂ) • ρ (p.m m : G)
  let g : Module.End ℂ W := (op.d m : ℂ) • σ (op.m m : G)
  refine (D.compression A a).invariant f g _ _ ?_ ?_ ?_ ?_ ?_ ?_ j l
  · intro x
    exact (map_smul (p.proj ρ) (p.d m : ℂ) (ρ (p.m m : G) x))
  · intro y
    exact (map_smul (op.proj σ) (op.d m : ℂ) (σ (op.m m : G) y))
  · exact ((D.pos.central m).map (ρ.comp p.P.subtype)).smul_right (p.d m : ℂ)
  · exact ((D.pos.central m).map (shift p ρ)).smul_right (p.d m : ℂ)
  · intro x y
    change A.B (f x) (g y) = A.B x y
    simp only [f, g, LinearMap.smul_apply, map_smul, D.common, A.inv, smul_smul,
      ← Units.val_mul]
    rw [mul_comm, D.modulus, Units.val_one, one_smul]
  · intro i
    let c := (MulAut.conj (p.m m : G)⁻¹).toMonoidHom
    have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
    obtain ⟨k,hk⟩ := L.basis (OpenSubgroup.comap c hc (L.K i))
    have e (r : G) : (p.m m : G) * c r = r * (p.m m : G) := by
      change _ * ((p.m m : G)⁻¹ * r * ((p.m m : G)⁻¹)⁻¹) = _
      rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]
    refine ⟨k, fun x hx => ?_, fun y hy => ?_⟩
    · apply (fixed ρ (L.K k)).smul_mem
      refine (mem_fixed _ _).mpr fun r hr => ?_
      rw [← mul_apply_eq_comp, ← map_mul, ← e, map_mul, mul_apply_eq_comp,
        (mem_fixed _ _).mp hx (c r) (hk hr)]
    · apply (fixed σ (L.K k)).smul_mem
      refine (mem_fixed _ _).mpr fun r hr => ?_
      rw [D.common, ← mul_apply_eq_comp, ← map_mul, ← e, map_mul, mul_apply_eq_comp,
        (mem_fixed _ _).mp hy (c r) (hk hr)]

end Opposite

variable [TopologicalSpace M] [IsTopologicalGroup M]

/-- Topological Levi data needed to preserve smoothness. -/
structure LeviTopology (p : Parabolic G M) : Prop where
  cont : Continuous p.m
  unramified : ∃ J : OpenSubgroup M, ∀ m ∈ J, p.d m = 1

omit [IsTopologicalGroup G] in
theorem LeviTopology.smooth (e : LeviTopology p) (h : Smooth ρ) : Smooth (p.r ρ) := by
  let _ := p.normal
  exact normalized_smooth p.U p.m p.d (h.restrict p.P) e.cont e.unramified

/-- Uniform shrinking of the opposite factor. Choose i so the Levi part of
Kᵢ lies in H and has trivial modulus. Then a sufficiently long translation
moves the opposite factor inside an arbitrary open subgroup J. -/
def Shrinking (p : Parabolic G M) (L : Levels G) (z : p.P) : Prop :=
  ∀ H : OpenSubgroup M, IsCompact (H : Set M) → ∃ i, ∀ J : OpenSubgroup G,
    ∃ n : ℕ, ∀ k ∈ L.K i, ∃ u : p.U, ∃ m ∈ H, p.d m = 1 ∧ ∃ j ∈ J,
      k * (z : G) ^ n = (u.val : G) * (z : G) ^ n * (p.m m : G) * j

omit [IsTopologicalGroup M] in
theorem Positive.admissible (D : Positive p L z) (h : Smooth ρ) (a : Admissible ρ)
    (sh : Shrinking p L z) : Admissible (p.r ρ) := by
  intro H hH
  obtain ⟨i,hi⟩ := sh H hH
  have := a _ (L.compact i)
  have le : fixed (p.r ρ) H ≤ (fixed ρ (L.K i)).map (p.proj ρ) := by
    intro w hw
    obtain ⟨x,rfl⟩ := Coinvariants.mk_surjective _ w
    obtain ⟨J,hJ⟩ := h x
    obtain ⟨n,hn⟩ := hi J
    have hb : (shift p ρ z ^ n) (p.proj ρ x) ∈ (fixed ρ (L.K i)).map (p.proj ρ) := by
      refine ⟨_, proj_mem L h i (ρ ((z : G) ^ n) x), ?_⟩
      refine project_const h (K := (L.K i).toSubgroup) (L.compact i) (p.proj ρ)
        (ρ ((z : G) ^ n) x) _ fun k hk => ?_
      obtain ⟨u,m,hm,hd,j,hj,e⟩ := hn k hk
      have hmx : p.proj ρ (ρ (p.m m : G) x) = p.proj ρ x := by
        have em : p.r ρ m (p.proj ρ x) = p.proj ρ x := (mem_fixed _ _).mp hw m hm
        rwa [Parabolic.r_mk, hd, Units.val_one, one_smul] at em
      rw [← mul_apply_eq_comp (ρ k), ← map_mul, e, map_mul, mul_apply_eq_comp, hJ _ hj,
        map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp]
      have ep (v : V) : p.proj ρ (ρ (u.val : G) v) = p.proj ρ v :=
        Coinvariants.mk_self_apply (p.rad ρ) u v
      rw [ep, ← map_pow, ← Subgroup.coe_pow, ← shift_mk, hmx]
    let X := D.tower h a
    obtain ⟨v,hv,ev⟩ := X.rewind i n (j := (X.S ^ n) (X.q x)) hb
    exact ⟨v,hv,X.pow_inj n ev⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

/-- The canonical invariant nondegenerate pairing of normalized Jacquet modules. -/
def Opposite.canonical (D : Opposite p op L z t) (A : Pair ρ σ) (a : Admissible σ)
    (e : LeviTopology p) (f : LeviTopology op) (sh : Shrinking p L z) :
    Pair (p.r ρ) (op.r σ) :=
  (D.compression A a).toPair (D.invariant A a) (e.smooth A.sv) (f.smooth A.sd)
    (D.pos.admissible A.sv A.adm sh)

namespace Pair

/-- The evaluation dual pair associated to an admissible representation. -/
def evaluationPair (hG : HasCompactOpen G) (h : Smooth ρ) (a : Admissible ρ) :
    Pair ρ (contra ρ) where
  B := pairing ρ
  left x he := by
    obtain ⟨J,hj,hx⟩ := compact_fix (ρ := ρ) (v := x) hG (h x)
    exact fixed_sep_left J hj h x ((mem_fixed J x).mpr hx) (fun φ _ => he φ)
  right φ he := Subtype.ext (LinearMap.ext he)
  inv g x y := by
    rw [pairing_apply, pairing_apply, contra_apply, ρ.inv_self_apply]
  sv := h
  sd := contra_smooth ρ
  adm := a

def reverse (A : Pair ρ σ) (a : Admissible σ) : Pair σ ρ :=
  ⟨A.B.flip, A.right, A.left, fun g x y => A.inv g y x, A.sd, A.sv, a⟩

variable (A : Pair ρ σ)

def identify (hc : HasCompactOpen G) : W →ₗ[ℂ] smoothPart ρ.dual :=
  A.B.flip.codRestrict _ fun w => by
    obtain ⟨U,hu⟩ := (A.range_iff hc _).mp ⟨w,rfl⟩
    exact smooth_of_fixed U hu

theorem identify_bijective (hc : HasCompactOpen G) :
    Function.Bijective (A.identify hc) := by
  refine ⟨fun _ _ h => A.inj (congrArg Subtype.val h), ?_⟩
  intro φ
  obtain ⟨K,hK⟩ := φ.property
  obtain ⟨w,hw⟩ := A.represents hc φ.val ⟨K,(dual_fixed_iff K _).mp hK⟩
  exact ⟨w, Subtype.ext hw⟩

def smoothEquiv (hc : HasCompactOpen G) : Representation.Equiv σ (contra ρ) :=
  Representation.Equiv.mk (LinearEquiv.ofBijective (A.identify hc) (A.identify_bijective hc))
    (fun g => LinearMap.ext fun w => Subtype.ext (LinearMap.ext fun v => by
      change A.B v (σ g w) = A.B (ρ g⁻¹ v) w
      simpa only [inv_inv] using (A.move g⁻¹ v w).symm))

end Pair

/-- Casselman duality, equivariantly for the Levi group. -/
def Opposite.duality (D : Opposite p op L z t) (hm : Pair.HasCompactOpen M) (h : Smooth ρ)
    (a : Admissible ρ) (e : LeviTopology p) (f : LeviTopology op) (sh : Shrinking p L z) :
    Representation.Equiv (op.r (contra ρ)) (contra (p.r ρ)) :=
  let A := Pair.evaluationPair ⟨L.K 0, L.compact 0⟩ h a
  (D.canonical A (admissible_contra h a) e f sh).smoothEquiv hm

/-- Second adjunction for admissible V. The induction pair and the Levi
pair are the remaining inputs, with all Jacquet pairing data constructed. -/
def Opposite.second {E : Type*} [AddCommGroup E] [Module ℂ E]
    (D : Opposite p op L z t) (hm : Pair.HasCompactOpen M) (h : Smooth ρ)
    (a : Admissible ρ) (e : LeviTopology p) (f : LeviTopology op) (sh : Shrinking p L z)
    {τ : Representation ℂ M W} {ε : Representation ℂ M E}
    (B : Pair τ ε) (I : Pair (p.i τ) (p.i ε)) :
    (p.i τ).IntertwiningMap ρ ≃ₗ[ℂ] τ.IntertwiningMap (op.r ρ) :=
  let hg : Pair.HasCompactOpen G := ⟨L.K 0,L.compact 0⟩
  let A := (Pair.evaluationPair hg h a).reverse (admissible_contra h a)
  p.second ρ τ op (contra ρ) ε hg hm I A (D.canonical A a e f sh) B

end LanglandsAutomorphic.TateAndAdjoint.Casselman
