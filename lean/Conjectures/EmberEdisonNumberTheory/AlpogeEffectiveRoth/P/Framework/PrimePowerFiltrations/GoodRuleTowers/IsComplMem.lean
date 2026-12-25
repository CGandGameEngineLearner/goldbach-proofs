module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LogEqExp

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.ValBotCellTheory
variable {L : Type*} [CompleteRankLattice L] {K : Sublattice L}

structure SublatticeMemMemIsComplData (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

theorem addIff_26 {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := RealValuedLattice.val_sup_add_val_inf (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, CompleteRankLattice.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (RealValuedLattice.aEqB_3 (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace SublatticeMemMemIsComplData
variable {e e' f f' : L}

theorem symm (h : SublatticeMemMemIsComplData K e e') : SublatticeMemMemIsComplData K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : SublatticeMemMemIsComplData K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem sBound_16 (h : SublatticeMemMemIsComplData K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem fIdentity_31 (h : SublatticeMemMemIsComplData K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine RealValuedLattice.aEqB_3 (h.sBound_16 hf c.disjoint.symm) ?_
  have h₁ := RealValuedLattice.val_sup_add_val_inf e f
  have h₂ := RealValuedLattice.val_sup_add_val_inf e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem normLeSingle (h : SublatticeMemMemIsComplData K e e') (g : SublatticeMemMemIsComplData K f f') (le : e ≤ f) : f' ≤ e' :=
  h.sBound_16 g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem supSupSupCommCutEq (h : SublatticeMemMemIsComplData K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) : (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem degreeOfLeN (h : SublatticeMemMemIsComplData K e e') (g : SublatticeMemMemIsComplData K f f') : SublatticeMemMemIsComplData K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.supSupSupCommCutEq h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem submoduleEqTop (h : SublatticeMemMemIsComplData K e e') (g : SublatticeMemMemIsComplData K f f') : SublatticeMemMemIsComplData K (e ⊔ f) (e' ⊓ f') := (h.symm.degreeOfLeN g.symm).symm

theorem antiAntitone (closed : RealValuedLattice.isAlgClosedIsLocalRing (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, SublatticeMemMemIsComplData K (e n) (e' n))
    (mono : Monotone e) : SublatticeMemMemIsComplData K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).normLeSingle (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, CompleteRankLattice.infLeInfLeftRelBoundEq mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [CompleteRankLattice.supLeSupLeftSupLeSupRightEq anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (addIff_26 compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((CompleteRankLattice.tendstoGtAtTop_7 mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((CompleteRankLattice.tendstoGtAtTop_6 anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [RealValuedLattice.subIdentity_3 (iInf_le e' n)]; linarith⟩
  · have up := CompleteRankLattice.tendstoGtAtTop_7 (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := CompleteRankLattice.tendstoGtAtTop_6 (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [CompleteRankLattice.infLeInfLeftRelBoundEq mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (addIff_26 (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end SublatticeMemMemIsComplData

def sublatticeInProof (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', SublatticeMemMemIsComplData K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.submoduleEqTop g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.degreeOfLeN g⟩

theorem sublatticeMembership (closed : RealValuedLattice.isAlgClosedIsLocalRing (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ sublatticeInProof K)
    (anti : Antitone e) : ⨅ n, e n ∈ sublatticeInProof K := by
  choose e' he using h
  exact ⟨_, (SublatticeMemMemIsComplData.antiAntitone closed (fun n => (he n).symm) fun m n l => (he n).normLeSingle (he m) (anti l)).symm⟩

theorem sublatticeInProof_3.{u} {L : Type u} [CompleteRankLattice L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : RealValuedLattice.isAlgClosedIsLocalRing (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : MeasurableSpaceMeasureFinCellData Ω L),
      (∀ e ∈ sublatticeInProof K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.MeasurableSetCellCondition S := by
  let _ : BoundedOrder (sublatticeInProof K) := Subtype.boundedOrder ⟨_, (SublatticeMemMemIsComplData.top hb ht).symm⟩ ⟨_, SublatticeMemMemIsComplData.top hb ht⟩
  let _ : DistribLattice (sublatticeInProof K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.supSupSupCommCutEq hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (sublatticeInProof K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (sublatticeInProof K)
  let ι : BoundedLatticeHom (sublatticeInProof K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := cellIdentity_7 (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, SublatticeMemMemIsComplData.antiAntitone closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, measurableSetInProof_11 (⟨e, he⟩ : sublatticeInProof K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.isComplCell hE
  rw [h₁, h₂] at compl ⊢
  exact he.fIdentity_31 hf.mem compl ▸ he.cut S hS

end ArithmeticProofFramework.ValBotCellTheory
