import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.LowerWaveFV1

namespace RoomModel
noncomputable section
def S : Sheet where
  Ob := PUnit.{2}
  El := PUnit.{2}
  grp := inferInstance
  adm _ := True
  fiber _ := ⊤
  pr _ := 0
  arrows _ _ := ⊤
  zero := PUnit.unit
  plus _ _ := PUnit.unit
  fst _ _ := 0
  snd _ _ := 0
  inl _ _ := 0
  inr _ _ := 0
  adm_bot := trivial
  adm_inf _ _ := trivial
  adm_sup _ _ := trivial
  adm_fiber _ := trivial
  pr_mem _ _ := AddSubgroup.mem_top _
  pr_self := by intros; exact Subsingleton.elim _ _
  pr_ne _ _ := Subsingleton.elim _ _
  adm_closed := by intro U _ _ _ _; exact U.zero_mem
  adm_finite _ := ⟨∅,fun _ _ => Subsingleton.elim _ _⟩
  src_rule _ _ := Subsingleton.elim _ _
  tgt_rule _ _ := AddSubgroup.mem_top _
  adm_map _ _ := trivial
  adm_comap _ _ := trivial
  id_rule _ := AddSubgroup.mem_top _
  comp_rule _ _ := AddSubgroup.mem_top _
  fiber_zero := by ext x; simp [Subsingleton.elim x (0:PUnit.{2})]
  fst_rule _ _ := AddSubgroup.mem_top _
  snd_rule _ _ := AddSubgroup.mem_top _
  inl_rule _ _ := AddSubgroup.mem_top _
  inr_rule _ _ := AddSubgroup.mem_top _
  fst_pair _ _ _ _ := Subsingleton.elim _ _
  snd_pair _ _ _ _ := Subsingleton.elim _ _
  pair_fst_snd _ _ _ := Subsingleton.elim _ _
  graph_rule _ _ _ _ _ _ := AddSubgroup.mem_top _

local instance : Subsingleton S.Ob := inferInstanceAs (Subsingleton PUnit.{2})
local instance : Subsingleton S.El := inferInstanceAs (Subsingleton PUnit.{2})
local instance : Subsingleton S.Cut := by
  refine ⟨fun a b => Cut.sg_injective ?_⟩
  ext x
  rw [Subsingleton.elim x 0]
  simp

local instance : Subsingleton S.Arr := by
  constructor
  rintro ⟨x,y,f,h⟩ ⟨u,v,g,k⟩
  have hx := Subsingleton.elim x u
  have hy := Subsingleton.elim y v
  have hf : f = g := by ext; exact Subsingleton.elim _ _
  subst u v g
  rfl

abbrev ab : S.Ab where
  incl X _ _ := X.id
  incl_tgt _ _ _ := rfl
  incl_mono _ _ _ := Subsingleton.elim _ _
  incl_im _ _ _ := Subsingleton.elim _ _
  proj X _ _ := X.id
  proj_src _ _ _ := rfl
  proj_epi _ _ _ := Subsingleton.elim _ _
  proj_ker _ _ _ := Subsingleton.elim _ _

def single {α : Type*} [Subsingleton α] (a : α) : Monoid α where
  one := a
  mul _ _ := a
  mul_assoc _ _ _ := rfl
  one_mul _ := Subsingleton.elim _ _
  mul_one _ := Subsingleton.elim _ _

abbrev tensor : S.Tensor where
  obMonoid := single S.zero
  arrMonoid := single S.zero.id
  braid X _ := X.id
  src_mul _ _ := Subsingleton.elim _ _
  tgt_mul _ _ := Subsingleton.elim _ _
  id_one := Subsingleton.elim _ _
  id_mul _ _ := Subsingleton.elim _ _
  comp_mul_comp _ _ := Subsingleton.elim _ _
  addMul _ _ := Subsingleton.elim _ _
  braid_on _ _ := ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  braid_braid _ _ := Subsingleton.elim _ _
  braid_nat _ _ := Subsingleton.elim _ _
  braid_mul _ _ _ := Subsingleton.elim _ _

local instance zeroLength : S.Length where
  eval _ := 0
  zero := rfl
  val _ _ := rfl
  map := by intros; exact zero_add _
  mono := fun _ _ _ => le_rfl

theorem complete : S.Complete where
  strict := by
    intro a b h
    exact (ne_of_lt h (Subsingleton.elim _ _)).elim
  complete U := by
    letI : Finite (Set.Iic U) := Finite.of_injective (fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)
    infer_instance

def kit : KitSpec where
  N := S
  ab := ab
  tensor := tensor
  length := zeroLength
  complete := complete
  beta := 1
  beta_pos := one_pos
  Law := True
  CostLimit := True
  FirstVar := True
  PosReturn := True
  WingReturn := True
  WingLift := True
  Freeze := True
  Recovery := True
  EndpointLaw := True
  Var := True
  Calib := True
  OfSky := True
  HasSites := True
  Root := Unit
  Slots := Unit
  SlotEval _ := Unit
  SlotLaw _ := True
  SlotNatural _ _ := True
  SlotRunOK _ _ := True
  SlotGateway _ := True
  Request _ := True
end
end RoomModel

theorem Conjectures.Bsd.WavefC10RoomService : (Conjectures.Bsd.LowerWaveFV1.RoomService) := by
  constructor
  intro W _ G _ a L _ S M law _
  exact ⟨⟨True,True,True,RoomModel.kit,S,M,law⟩,rfl,trivial⟩
