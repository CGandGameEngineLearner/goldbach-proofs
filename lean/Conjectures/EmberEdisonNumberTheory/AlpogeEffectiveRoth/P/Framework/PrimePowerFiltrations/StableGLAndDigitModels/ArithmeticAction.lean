module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

@[expose] public section

open Finsupp
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory
variable {q : ℕ} (ι : ℕ ↪ ℕ)

theorem iffBoth {l l' : ℕ} : coordIndex q l = coordIndex q l' ↔ l = l' := ⟨congrArg Prod.snd, congrArg _⟩

theorem coordIff (hq : 2 ≤ q) {l : ℕ} {ω ω' : MixedSampleSpace} : coordVar q l ω = coordVar q l ω' ↔ ω (coordIndex q l) = ω' (coordIndex q l) := by
  refine ⟨fun h => Fin.ext ?_, fun h => by rw [coordVar, coordVar, h]⟩
  have lt : ∀ ω : MixedSampleSpace, (ω (coordIndex q l) : ℕ) < q := fun ω => (ω (coordIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω')] at this

variable (q) in
def ev (ω : MixedSampleSpace) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q := linearCombination (ZMod q) fun l => coordVar q (ι l) ω
theorem singleEqCoord (ω : MixedSampleSpace) (l : ℕ) : ev q ι ω (single l 1) = coordVar q (ι l) ω := by simp [ev]
theorem evalIdentity_5 {ω ω' : MixedSampleSpace} {a : ℕ →₀ ZMod q} (h : ∀ l ∈ a.support, ω (coordIndex q (ι l)) = ω' (coordIndex q (ι l))) :
    ev q ι ω a = ev q ι ω' a :=
  Finsupp.sum_congr fun l hl => by simp only [coordVar, h l hl]

open Classical in
def matrixEqAeval_2 (ω : MixedSampleSpace) (x : ℕ → ZMod q) : MixedSampleSpace := fun n =>
  if h : ∃ l, coordIndex q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n
theorem diteEqRightNotExistsEq (ω : MixedSampleSpace) (x : ℕ → ZMod q) {n : MixedAlphabetIndex} (h : ∀ l, coordIndex q (ι l) ≠ n) : matrixEqAeval_2 ι ω x n = ω n :=
  dite_eq_right (not_exists.2 h)
theorem coordIdentity_21 (hq : 2 ≤ q) (ω : MixedSampleSpace) (x : ℕ → ZMod q) (l : ℕ) : coordVar q (ι l) (matrixEqAeval_2 ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩
  have h : ∃ l', coordIndex q (ι l') = coordIndex q (ι l) := ⟨l, rfl⟩
  have size : CoordinateAlphabet.size (coordIndex q (ι l)) = q := Nat.sub_add_cancel hq
  rw [coordVar, matrixEqAeval_2, dite_eq_left h, ι.injective (iffBoth.1 h.choose_spec), Fin.val_ofNat, size, ZMod.natCast_mod,
    ZMod.natCast_zmod_val]
theorem coordIffNotExistsEq (hq : 2 ≤ q) {ω ω' : MixedSampleSpace} (h : ∀ l, coordVar q (ι l) ω = coordVar q (ι l) ω')
    (h' : ∀ n, (∀ l, coordIndex q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := by
  funext n
  by_cases hn : ∃ l, coordIndex q (ι l) = n
  · obtain ⟨l, rfl⟩ := hn
    exact (coordIff hq).1 (h l)
  · exact h' n (not_exists.1 hn)

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : MixedSampleSpace) : MixedSampleSpace := matrixEqAeval_2 ι ω fun l => ev q ι ω (f (single l 1))
theorem evalIdentity_57 (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : MixedSampleSpace) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  refine LinearMap.congr_fun (f := ev q ι (pull ι f ω)) (g := ev q ι ω ∘ₗ f) (lhom_ext' fun l => ?_) a
  ext
  simp [singleEqCoord, pull, coordIdentity_21 ι hq]
theorem pullIdentity_16 (hq : 2 ≤ q) (ω : MixedSampleSpace) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  coordIffNotExistsEq ι hq (fun l => by rw [← singleEqCoord, evalIdentity_57 ι hq, Module.End.one_apply, singleEqCoord]) fun _ => diteEqRightNotExistsEq ι _ _
theorem pullIdentity_18 (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : MixedSampleSpace) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) := by
  refine coordIffNotExistsEq ι hq (fun l => ?_) fun n hn => ?_
  · rw [← singleEqCoord, ← singleEqCoord, evalIdentity_57 ι hq, evalIdentity_57 ι hq, evalIdentity_57 ι hq, Module.End.mul_apply]
  · rw [pull, pull, pull, diteEqRightNotExistsEq ι _ _ hn, diteEqRightNotExistsEq ι _ _ hn, diteEqRightNotExistsEq ι _ _ hn]

def arithmeticActionImpl (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm MixedSampleSpace where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by rw [← pullIdentity_18 ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pullIdentity_16 ι hq ω
      right_inv ω := by rw [← pullIdentity_18 ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pullIdentity_16 ι hq ω }
  map_one' := Equiv.ext (pullIdentity_16 ι hq)
  map_mul' g h := Equiv.ext (pullIdentity_18 ι hq h.symm.toLinearMap g.symm.toLinearMap)
theorem arithmeticActionIdentity_71 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : MixedSampleSpace) (a : ℕ →₀ ZMod q) :
    ev q ι ((arithmeticActionImpl ι hq g).symm ω) a = ev q ι ω (g a) := evalIdentity_57 ι hq _ ω a
theorem arithmeticActionIdentity_67 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : MixedSampleSpace) {n : MixedAlphabetIndex}
    (h : ∀ l, coordIndex q (ι l) ≠ n) : (arithmeticActionImpl ι hq g).symm ω n = ω n :=
  diteEqRightNotExistsEq ι ω (fun l => ev q ι ω (g (single l 1))) h

theorem renamingGt_2 (hq : 2 ≤ q) {π : Equiv.Perm MixedSampleSpace} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (formsImpl : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a)) (other : ∀ ω n, (∀ l, coordIndex q (ι l) ≠ n) → π.symm ω n = ω n)
    {T : Finset ℕ} (signIdentity : ∀ l ∉ T, g (single l 1) = single l 1) (isOpenMemTarget : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => coordIndex q (ι l)) := by
  refine Renaming.fderivIdentity (g := π.symm) ⟨fun ω => funext fun ⟨n, hn⟩ => ?_, fun ω ω' h => funext fun ⟨n, hn⟩ => ?_⟩
  · by_cases e : ∃ l, coordIndex q (ι l) = n
    · obtain ⟨l, rfl⟩ := e
      refine (coordIff hq).1 ?_
      rw [← singleEqCoord, formsImpl, signIdentity l fun hl => hn (Finset.mem_image_of_mem _ hl), singleEqCoord]
    · exact other ω n (not_exists.1 e)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    refine (coordIff hq).1 ?_
    rw [← singleEqCoord, ← singleEqCoord, formsImpl, formsImpl]
    exact evalIdentity_5 ι fun k hk => congrFun h ⟨_, Finset.mem_image_of_mem _ (isOpenMemTarget l hl hk)⟩

end ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory
