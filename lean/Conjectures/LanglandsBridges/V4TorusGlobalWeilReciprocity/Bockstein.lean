import Mathlib.Tactic.Abel
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Finite

namespace LB4
noncomputable section

variable {n m p : ℕ} {F : Type} [Field F] [NeZero m]

abbrev Cyc (m : ℕ) := Multiplicative (ZMod m)

def coordinates (f : Y n → Cyc m) : M n := fun i => (f (dualCoord n i)).toAdd.val

theorem coord_apply (i : Fin n) (x : M n) : dualCoord n i x = x i := by
  change (Pi.basisFun ℤ (Fin n)).dualBasis i x = x i
  rw [Module.Basis.dualBasis_apply,Pi.basisFun_repr]

theorem coordinates_eval (f : Y n → Cyc m) (ha : ∀ μ ν, f (μ+ν) = f μ * f ν)
    (μ : Y n) : (μ (coordinates f) : ZMod m) = (f μ).toAdd := by
  let ψ (ν : Y n) := Multiplicative.ofAdd (ν (coordinates f) : ZMod m)
  have hp (ν ρ : Y n) : ψ (ν+ρ) = ψ ν * ψ ρ := by
    simp only [ψ,AddMonoidHom.add_apply,Int.cast_add,ofAdd_add]
  have he (i : Fin n) : ψ (dualCoord n i) = f (dualCoord n i) := by
    unfold ψ
    rw [coord_apply]
    change Multiplicative.ofAdd (((f (dualCoord n i)).toAdd.val : ℤ) : ZMod m) = _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    rfl
  have h := dual_trivial (fun ν => ψ ν / f ν) (fun ν ρ => by
      rw [ha,hp,mul_div_mul_comm]) (fun i => div_eq_one.mpr (he i)) μ
  exact congrArg Multiplicative.toAdd (div_eq_one.mp h)

variable (a : Action F n) (c : Aut F → Y n → Cyc m)

def delta (s h : Aut F) : M n :=
  coordinates (c s) + a s (coordinates (c h)) - coordinates (c (s*h))

def boundary (s h : Aut F) : M n := fun i => delta a c s h i / (m : ℤ)

variable (hadd : ∀ g ∈ Weil p F, ∀ μ ν, c g (μ+ν) = c g μ * c g ν)
    (hcc : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ,
      c (g*h) μ = c g μ * c h (twist a g μ))

include hadd hcc in
theorem m_boundary (s h : Aut F) (hs : s ∈ Weil p F) (hh : h ∈ Weil p F) :
    m • boundary a c s h = delta a c s h := by
  funext i
  have hd : (m : ℤ) ∣ delta a c s h i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← coord_apply i (delta a c s h)]
    unfold delta
    rw [map_sub,map_add,Int.cast_sub,Int.cast_add,coordinates_eval _ (hadd _ hs),
      coordinates_eval _ (hadd _ (weil_mul hs hh))]
    have hu := coordinates_eval _ (hadd h hh) (twist a s (dualCoord n i))
    change (dualCoord n i (a s (coordinates (c h))) : ZMod m) = _ at hu
    rw [hu,hcc _ hs _ hh,toAdd_mul,sub_self]
  change m • (delta a c s h i / (m : ℤ)) = _
  rw [nsmul_eq_mul,Int.mul_ediv_cancel' hd]

include hadd hcc in
theorem boundary_is_cocycle (s h k : Aut F) (hs : s ∈ Weil p F)
    (hh : h ∈ Weil p F) (hk : k ∈ Weil p F) :
    boundary a c s h + boundary a c (s*h) k =
      a s (boundary a c h k) + boundary a c s (h*k) := by
  apply (nsmul_right_injective (M := M n) (NeZero.ne m))
  dsimp only
  rw [smul_add,smul_add,← map_nsmul,m_boundary a c hadd hcc _ _ hs hh,
    m_boundary a c hadd hcc _ _ (weil_mul hs hh) hk,m_boundary a c hadd hcc _ _ hh hk,
    m_boundary a c hadd hcc _ _ hs (weil_mul hh hk)]
  simp only [delta,map_add,map_sub,map_mul,LinearEquiv.mul_apply,mul_assoc]
  abel

omit [NeZero m] in
theorem coord_trivial (s : Aut F) (hs : ∀ μ, c s μ = 1) :
    coordinates (c s) = 0 := by
  funext i
  simp [coordinates,hs]

omit [NeZero m] in
include hcc in
theorem boundary_trivial (s h : Aut F) (hs : s ∈ Weil p F) (hh : h ∈ Weil p F)
    (ha : a s = 1) (hc : ∀ μ, c s μ = 1) :
    boundary a c s h = 0 ∧ boundary a c h s = 0 := by
  have he : c (s*h) = c h := by
    funext μ
    have he' : twist a s μ = μ := by
      apply AddMonoidHom.ext
      intro x
      change μ (a s x) = μ x
      rw [ha]
      rfl
    rw [hcc _ hs _ hh,hc,he',one_mul]
  have he' : c (h*s) = c h := by
    funext μ
    rw [hcc _ hh _ hs,hc,mul_one]
  constructor <;> funext i <;> simp [boundary,delta,he,he',coord_trivial c s hc,ha]

theorem weil_pow {s : Aut F} (hs : s ∈ Weil p F) (i : ℕ) : s^i ∈ Weil p F := by
  induction i with
  | zero => rw [pow_zero];exact geometric_in_weil (geom_one F p)
  | succ i ih => rw [pow_succ];exact weil_mul ih hs

include hadd hcc in
theorem telescope_boundary (s : Aut F) (hs : s ∈ Weil p F) (μ : Y n)
    (hμ : ∀ i : ℕ, ∀ x, μ (a (s^i) x) = μ x) (r : ℕ) :
    (m : ℤ) * (∑ i ∈ Finset.range r, μ (boundary a c (s^i) s)) =
      μ (coordinates (c 1)) + r * μ (coordinates (c s)) - μ (coordinates (c (s^r))) := by
  induction r with
  | zero => simp
  | succ i ih =>
    have he := congrArg μ (m_boundary a c hadd hcc _ _ (weil_pow hs i) hs)
    rw [map_nsmul,nsmul_eq_mul,delta,map_sub,map_add,hμ,← pow_succ] at he
    rw [Finset.sum_range_succ,mul_add,he,ih,Nat.cast_succ]
    ring

end
end LB4
