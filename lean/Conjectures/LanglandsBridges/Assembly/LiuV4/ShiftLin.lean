import Conjectures.LanglandsBridges.Assembly.LiuV4.Shift
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 4000000
variable {F E I J : Type} [Field F] [Field E] [Fintype I] [DecidableEq I] [Fintype J]
  {d : G F → U I (B F)} {σ : G F →* Equiv.Perm I} {b : J → M I (B F)}
  (e : B F →+* E)
theorem shiftLin (hb : ∀ k, fixM d σ (b k)) (g : G F) (u : J → E)
    (x : U I E) (hx : x.val = lin (e.mapMatrix ∘ b) u) :
    (shift (σ g) (ICv.mp e (d g)) x).val = lin ((eg e g).mapMatrix ∘ b) u := by
  let a := ICv.mp e (d g)
  let R := Matrix.reindexAlgEquiv E E (σ g).symm
  have h (k : J) : R (a.inv * e.mapMatrix (b k) * a.val) = (eg e g).mapMatrix (b k) := by
    have ht := (hb k).2 g
    rw [twist_eq] at ht
    have ht' := congrArg e.mapMatrix ht
    rw [map_mul,map_mul] at ht'
    let y := Matrix.of fun i j => g (b k ((σ g)⁻¹ i) ((σ g)⁻¹ j))
    change a.val * e.mapMatrix y * a.inv = e.mapMatrix (b k) at ht'
    rw [← ht',← mul_assoc,← mul_assoc,a.inv_val,one_mul,mul_assoc,a.inv_val,mul_one]
    ext i j
    change e (g (b k ((σ g)⁻¹ (σ g i)) ((σ g)⁻¹ (σ g j)))) = _
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rfl
  change R (a.inv * x.val * a.val) = _
  rw [hx,lin,lin,Finset.mul_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_smul_comm,smul_mul_assoc,map_smul]
  exact congrArg (u k • ·) (h k)

variable [TopologicalSpace E] [IsTopologicalDivisionRing E] [DecidableEq J]
theorem readGround (L : IntermediateField F (B F)) [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (hi : LinearIndependent (B F) b) (hb : ∀ k, fixM d σ (b k)) (hl : ∀ k i j, b k i j ∈ L)
    (u : J → E) (x : U I E) (hx : x.val = lin (e.mapMatrix ∘ b) u)
    (ho : ∀ i j, (fun g : G F => (shift (σ g) (ICv.mp e (d g)) x).val i j) ∈ orbitSpan e L) :
    ∀ k, u k ∈ ground e := by
  obtain ⟨l,hbi,hL⟩ := smallDual hi L hl
  intro k
  apply orbit_ground e L
  have eq : (fun _ : G F => u k) = fun g =>
      proj ((eg e g).mapMatrix (l k)) (shift (σ g) (ICv.mp e (d g)) x).val := by
    funext g
    rw [shiftLin e hb g u x hx]
    exact ((hbi.map (eg e g)).read u k).symm
  rw [eq]
  exact projOrbit e L _ (hL k) _ ho
end LiuGlobalTransfer.Extension
