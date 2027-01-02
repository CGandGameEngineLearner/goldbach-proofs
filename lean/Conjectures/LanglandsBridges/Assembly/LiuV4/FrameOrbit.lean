import Conjectures.LanglandsBridges.Assembly.LiuV4.OrbitGround
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 4000000
variable {F E I J : Type} [Field F] [Field E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem smallDual {b : J → M I (B F)} (hi : LinearIndependent (B F) b)
    (L : IntermediateField F (B F)) (hb : ∀ k i j, b k i j ∈ L) :
    ∃ l : J → M I (B F), bi l b ∧ ∀ k i j, l k i j ∈ L := by
  let c : J → M I L := fun k => Matrix.of fun i j => ⟨_,hb k i j⟩
  let f := L.val.toRingHom
  have eq : f.mapMatrix ∘ c = b := rfl
  have hc : LinearIndependent L c := by
    apply Fintype.linearIndependent_iffₛ.mpr
    intro u v h
    have e : lin c u = lin c v := h
    have t := congrArg f.mapMatrix e
    rw [lin_mp,lin_mp,eq] at t
    have s := Fintype.linearIndependent_iffₛ.mp hi _ _ t
    exact fun i => Subtype.ext (s i)
  let u := Fintype.linearCombination L c
  have hu : Function.Injective u := linearIndependent_iff_injective_fintypeLinearCombination.mp hc
  obtain ⟨r,he⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let d : J → M I L := fun i => Matrix.of fun s t => r (Matrix.single s t 1) i
  have hd : bi d c := by
    intro i j
    have ee : proj (d i) (c j) = r (c j) i := projs r (c j) i
    have h : u (Pi.single j 1) = c j := by
      simp [u,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
    have er : r (c j) = Pi.single j 1 := h ▸ LinearMap.congr_fun he (Pi.single j 1)
    rw [ee,er,Pi.single_apply]
  exact ⟨f.mapMatrix ∘ d,hd.map f,fun k i j => (d k i j).property⟩

variable [TopologicalSpace E] [IsTopologicalDivisionRing E] (e : B F →+* E)
    (L : IntermediateField F (B F))
noncomputable abbrev eg (g : G F) := e.comp g.toRingHom
omit [DecidableEq J] in
theorem linOrbit (b : J → M I (B F)) (hb : ∀ k i j, b k i j ∈ L) (u : J → E)
    (hu : ∀ k, u k ∈ ground e) (i j : I) :
    (fun g : G F => lin ((eg e g).mapMatrix ∘ b) u i j) ∈ orbitSpan e L := by
  have eq : (fun g : G F => lin ((eg e g).mapMatrix ∘ b) u i j) =
      ∑ k, fun g : G F => u k * e (g (b k i j)) := by
    funext g
    simp only [lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_apply]
    rfl
  rw [eq]
  exact sum_mem fun k _ => mul_mem (orbit_const e L _ (hu k)) (orbit_gen e L _ (hb k i j))


theorem projOrbit (l : M I (B F)) (hl : ∀ i j, l i j ∈ L) (x : G F → M I E)
    (hx : ∀ i j, (fun g => x g i j) ∈ orbitSpan e L) :
    (fun g => proj ((eg e g).mapMatrix l) (x g)) ∈ orbitSpan e L := by
  have eq : (fun g => proj ((eg e g).mapMatrix l) (x g)) =
      ∑ i, ∑ j, fun g : G F => x g i j * e (g (l i j)) := by
    funext g
    simp only [proj,Finset.sum_apply]
    rfl
  rw [eq]
  exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (hx i j) (orbit_gen e L _ (hl i j))

theorem polyOrbit {Z : Type} (x : G F → Z → E)
    (hx : ∀ i, (fun g => x g i) ∈ orbitSpan e L) (f : MvPolynomial Z ℤ) :
    (fun g => MvPolynomial.eval₂ (Int.castRingHom E) (x g) f) ∈ orbitSpan e L := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact orbit_const e L _ (by simp)
  | add f h hf hh =>
    simp only [MvPolynomial.eval₂_add]
    exact add_mem hf hh
  | mul_X f i hf =>
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    exact mul_mem hf (hx i)
end LiuGlobalTransfer.Extension
