module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem monotoneLLe (f : M.subalgebraEnd) {A B : M.Sub ι} (h : A ≤ B) : A.subInProof_3 f ≤ B.subInProof_3 f :=
  (galoisConnectionSub f).monotone_l h

theorem negMemLeAntisymmEq (f : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 (-f) = A.subInProof_3 f := by
  have le : ∀ g : M.subalgebraEnd, A.subInProof_3 (-g) ≤ A.subInProof_3 g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.subInProof_3 g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem subBound_9 (f g : M.subalgebraEnd) : (⊤ : M.Sub ι).subInProof_3 (f * g) ≤ (⊤ : M.Sub ι).subInProof_3 f := by
  rw [mulIdentity_15]
  exact monotoneLLe f le_top

theorem subIff_8 {f : M.subalgebraEnd} : (⊤ : M.Sub Unit).subInProof_3 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ botIdentity ⊤⟩
  exact congrFun (subIff_3.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem subIdentity_68 (f : M.subalgebraEnd) : (⊤ : M.Sub ι).subInProof_3 f = ((⊤ : M.Sub Unit).subInProof_3 f).pow ι := by
  rw [← subMatrixEq_4, subEqTop_3]

theorem linearMapCongrFunEq_3 {e : M.subalgebraEnd} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).subInProof_3 e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem valueEqZero_272 {e e' : M.subalgebraEnd} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).subInProof_3 e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem subIdentity_71 {e e' : M.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).subInProof_3 (e + e') = (⊤ : M.Sub ι).subInProof_3 e ⊔ (⊤ : M.Sub ι).subInProof_3 e' ∧
      (⊤ : M.Sub ι).subInProof_3 e ⊓ (⊤ : M.Sub ι).subInProof_3 e' = ⊥ := by
  refine ⟨le_antisymm (addBound_11 e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => subIff_3.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using subBound_9 (ι := ι) (e + e') e
  · simpa only [add_mul, heImpl, h, zero_add] using subBound_9 (ι := ι) (e + e') e'
  · exact (linearMapCongrFunEq_3 he hx.1 i).symm.trans (valueEqZero_272 h hx.2 i)

theorem submoduleSystemEqBot {f : M.subalgebraEnd} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ subInProof_18 f ⊥ = ⊥ :=
  bot_unique fun _ hx => subIff_3.2 <| funext fun i =>
    hf ((congrFun (subIff_3.1 (iffIffSub_2.1 hx.2)) i).trans (map_zero f.1).symm)

theorem inrIff_10 (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.subalgebraEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have statement_eq_proof_type : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact statement_eq_proof_type ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem fromColsEqComapSubmodule (f : M.subalgebraEnd) : (evalDistinctEqComapSubmodule f).map (selImpl R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => selIff.2 ⟨Sum.elim y fun _ => f.1 (y ()), comapSubmoduleIffInr.2 rfl, rfl⟩

theorem selEqSub (f g : M.subalgebraEnd) :
    (evalDistinctEqComapSubmodule f ⊓ evalDistinctEqComapSubmodule g).map (selImpl R Sum.inl) = (⊥ : M.Sub Unit).subInProof_18 (f - g) := by
  refine Sub.ext fun y => selIff.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact subIff_3.2 (funext fun _ => sub_eq_zero.2 ((comapSubmoduleIffInr.1 hx.1).symm.trans (comapSubmoduleIffInr.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨comapSubmoduleIffInr.2 rfl, comapSubmoduleIffInr.2
      (sub_eq_zero.1 (congrFun (subIff_3.1 (iffIffSub_2.1 hy)) ()))⟩, rfl⟩
end Elements

section absSubNonpos
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem addBound_38 (A B : M.Sub ι) : rank (A ⊔ B) ≤ rank A + rank B := by
  linarith [rank_sup_add_rank_inf A B, valueNonneg_5 (A ⊓ B)]

theorem valueNonneg_51 (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) : rank (M := M) (S.subInProof_3 f) ≤ rank S := by
  linarith [subIdentity_6 f S, valueNonneg_5 (M := M) (S ⊓ subInProof_18 f ⊥)]

theorem addZero_2 {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Function.Injective f.1) (S : M.Sub ι) :
    rank (M := M) (S.subInProof_3 f) = rank S := by
  rw [subIdentity_6 f S, submoduleSystemEqBot hf, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem inrIff_2 (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : rank (Γ.map (selImpl R Sum.inl) : M.Sub Unit) = M.mass)
    (h₂ : rank Γ = M.mass) : ∃ f : M.toSubmoduleSystem.subalgebraEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have gEqInl : (Γ.map (selImpl R Sum.inl) : M.Sub Unit) = ⊤ := CompleteRankLattice.aEqTop (L := M.Sub Unit) h₁.ge
  have split := rank_eq_rank_map_add_rank_inf_ker (selImpl R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.comap (selImpl R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    CompleteRankLattice.aEqBot (L := M.Sub (Unit ⊕ Unit)) (by rw [subCardEq]; linarith)
  refine inrIff_10 Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := selIff.1 (gEqInl.ge (xMemSub fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (subIff_3.1 (ker.le ⟨hx, comapSubmoduleIff_2.2 (subIff_3.2 (funext fun _ => h))⟩)) _

theorem selIdentity_5 {f : M.toSubmoduleSystem.subalgebraEnd} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ evalDistinctEqComapSubmodule f) :
    rank (G.map (selImpl R Sum.inl) : M.Sub Unit) = rank G := by
  have ker : G ⊓ Sub.comap (selImpl R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (subIff_3.1 (comapSubmoduleIff_2.1 hx.2)) ()
    refine subIff_3.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [comapSubmoduleIffInr.1 (h hx.1), fst, map_zero]; rfl)
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem selIdentityLeRfl (f : M.toSubmoduleSystem.subalgebraEnd) : rank (M := M) (evalDistinctEqComapSubmodule f) = M.mass := by
  rw [← selIdentity_5 le_rfl, fromColsEqComapSubmodule, FiniteMassSubmoduleSystem.mass]

theorem subMeet (f g : M.toSubmoduleSystem.subalgebraEnd) : RealValuedLattice.rankDistance (L := M.Sub (Unit ⊕ Unit)) (evalDistinctEqComapSubmodule f) (evalDistinctEqComapSubmodule g) =
    2 * rank ((⊤ : M.Sub Unit).subInProof_3 (f - g) : M.Sub Unit) := by
  have meet := selIdentity_5 (M := M) (inf_le_left : evalDistinctEqComapSubmodule f ⊓ evalDistinctEqComapSubmodule g ≤ evalDistinctEqComapSubmodule f)
  have cNePow := rank_sup_add_rank_inf (M := M) (evalDistinctEqComapSubmodule f) (evalDistinctEqComapSubmodule g)
  have rank := subIdentity_6 (f - g) (⊤ : M.Sub Unit)
  rw [selEqSub] at meet
  rw [selIdentityLeRfl, selIdentityLeRfl, FiniteMassSubmoduleSystem.mass] at cNePow
  rw [top_inf_eq] at rank
  rw [RealValuedLattice.rankDistance, subCardEq, subCardEq]
  linarith

theorem relLeCard (f g : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) : RealValuedLattice.rel (S.subInProof_3 f : M.Sub ι) (S.subInProof_3 g) ≤
    Fintype.card ι * rank ((⊤ : M.Sub Unit).subInProof_3 (f - g) : M.Sub Unit) := by
  have le : S.subInProof_3 f ≤ S.subInProof_3 g ⊔ (⊤ : M.Sub ι).subInProof_3 (f - g) := by
    have := addBound_11 g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (monotoneLLe _ le_top) _)
  have := (powLePowLeftSuccLeSuccLe (M := M) (sup_le le le_sup_left)).trans (addBound_38 _ _)
  rw [subIdentity_68, subEqCard_2] at this
  rw [RealValuedLattice.relEqSub_2, subCardEq, subCardEq]
  linarith

theorem existsLimSig (f : ℕ → M.toSubmoduleSystem.subalgebraEnd)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, rank (Sub.subInProof_3 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleSystem.subalgebraEnd, Tendsto (fun n => rank (Sub.subInProof_3 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := RealValuedLattice.existsLimSig (L := M.Sub (Unit ⊕ Unit)) (fun n => evalDistinctEqComapSubmodule (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [subMeet (f m) (f n), hN m hm n hn]
  have length : rank Γ = M.mass := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [subCardEq, selIdentityLeRfl] using RealValuedLattice.subBound (L := M.Sub _) (evalDistinctEqComapSubmodule (f n)) Γ
  have gEqInl : rank (Γ.map (selImpl R Sum.inl) : M.Sub Unit) = M.mass := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (subBound_7 (selImpl R Sum.inl) _ Γ))).symm
    rw [fromColsEqComapSubmodule]
    exact RealValuedLattice.subBound (L := M.Sub Unit) ⊤ (Γ.map (selImpl R Sum.inl))
  obtain ⟨g, hg⟩ := inrIff_2 Γ gEqInl length
  obtain rfl : Γ = evalDistinctEqComapSubmodule g := Sub.ext fun x => (hg x).trans comapSubmoduleIffInr.symm
  simp only [subMeet] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end absSubNonpos

end ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
