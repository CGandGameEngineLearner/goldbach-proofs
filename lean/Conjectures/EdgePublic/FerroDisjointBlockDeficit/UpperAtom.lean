import Conjectures.EdgePublic.FerroDisjointBlockDeficit.UpperEnergy

noncomputable section
namespace FTOD.EndWindow.Upper
open Finset NormedSpace Patch Axis
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)}

abbrev Fib (G : Finset (X l)) := Finset ↥G → M l

def gen (B G : Finset (X l)) : Module.End ℝ (Fib G) where
  toFun z I := Pulse.both (-ham 1 univ) (ham 1 (free B G I)) (z I)
  map_add' a b := by ext I : 1; rw [Pi.add_apply,Pi.add_apply,map_add]
  map_smul' a z := by ext I : 1; rw [Pi.smul_apply,Pi.smul_apply,map_smul]; rfl

def atom (A : Finset ↥G) (Y : M l) : Fib G :=
  fun I => if A ⊆ I then Y else 0

def test (B G : Finset (X l)) (β : ℝ) (q : ℕ) (s : ℝ) : Fib G →ₗ[ℝ] ℝ where
  toFun z := ∑ I, Matrix.trace (exp (spinH l β) * z I * packet B G q s I)
  map_add' a b := by simp only [Pi.add_apply,mul_add,add_mul,Matrix.trace_add,sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Finset.smul_sum]
    rfl

theorem test_atom (B : Finset (X l)) (β : ℝ) (q : ℕ) (s : ℝ) (A : Finset ↥G) (Y : M l) :
    test B G β q s (atom A Y) =
      Matrix.trace (exp (spinH l β) * Y * packetSum B G q s A) := by
  rw [packetSum,Finset.mul_sum,Matrix.trace_sum]
  change (∑ I, Matrix.trace (exp (spinH l β)* atom A Y I * packet B G q s I)) = _
  refine sum_congr rfl fun I _ => ?_
  unfold atom
  split <;> simp

def cover (B : Finset (X l)) (A : Finset ↥G) := A.biUnion (fun i => slide B i.val)

theorem cover_bound (B : Finset (X l)) (A : Finset ↥G) :
    (cover B A).card ≤ A.card * B.card := by
  exact card_biUnion_le.trans_eq (by simp [slide])

theorem owned (hG : Tiling B G) (x : X l) : ∃ i : G, x ∈ slide B i.val := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (show x ∈ G.biUnion (slide B) by rw [hG.cover]; simp)
  exact ⟨⟨i,hi⟩,hx⟩

def owner (hG : Tiling B G) (x : X l) : ↥G := Classical.choose (owned hG x)

theorem owner_spec (hG : Tiling B G) (x : X l) (I : Finset ↥G) :
    x ∈ cover B I ↔ owner hG x ∈ I := by
  have he : x ∈ slide B (owner hG x).val := Classical.choose_spec (owned hG x)
  constructor
  · intro hh
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hh
    have eq : owner hG x = i := by
      by_contra hn
      exact disjoint_left.mp (hG.separate (owner hG x).property i.property
        (fun h => hn (Subtype.ext h))) he hx
    exact eq.symm ▸ hi
  · intro hh
    exact mem_biUnion.mpr ⟨_,hh,he⟩

theorem owner_incidence (hG : Tiling B G) (e : Bonds l) (I : Finset ↥G) :
    e ∈ touch (cover B I) ↔ owner hG e.1 ∈ I ∨ owner hG (FSM.tip e) ∈ I := by
  rw [touch_iff,owner_spec hG,owner_spec hG]

def cutTerm (B : Finset (X l)) (A : Finset ↥G) (Y : M l) (e : Bonds l) : Fib G :=
  fun I => if A ⊆ I ∧ e ∈ touch (cover B I) then Y * edge e else 0

theorem cut_split (hG : Tiling B G) (A : Finset ↥G) (Y : M l) (e : Bonds l) :
    let i := owner hG e.1
    let j := owner hG (FSM.tip e)
    cutTerm B A Y e =
      atom (insert i A) (Y*edge e) + atom (insert j A) (Y*edge e) -
      atom (insert i (insert j A)) (Y*edge e) := by
  let i := owner hG e.1
  let j := owner hG (FSM.tip e)
  funext I
  simp only [cutTerm,owner_incidence hG,Pi.add_apply,Pi.sub_apply,atom,insert_subset_iff]
  by_cases ha : A ⊆ I <;> by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
    simp [i,j] at hi hj <;> simp [ha,hi,hj]

theorem full_minus_free (B : Finset (X l)) (I : Finset ↥G) :
    ham 1 univ - ham 1 (free B G I) = ∑ e ∈ touch (cover B I), edge e := by
  rw [ham,ham,one_smul,one_smul,sub_eq_iff_eq_add',free]
  exact (sum_sdiff (subset_univ (touch (cover B I)))).symm

theorem gen_atom (A : Finset ↥G) {Y : M l} {S : Finset (X l)} (hy : Supported S Y) :
    gen B G (atom A Y) =
      -(∑ e ∈ touch S, atom A (hit Y e)) - ∑ e : Bonds l, cutTerm B A Y e := by
  have he : ham 1 univ * Y + Y * (-ham 1 univ) = ∑ e ∈ touch S, hit Y e := by
    change ad 1 univ Y = _
    rw [ad_cut hy,univ_inter,one_smul]
  funext I
  change -ham 1 univ * atom A Y I + atom A Y I * ham 1 (free B G I) = _
  simp only [Pi.neg_apply,Pi.sub_apply,Finset.sum_apply,cutTerm,atom]
  by_cases h : A ⊆ I
  · simp only [h,true_and,ite_true]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,← Finset.mul_sum,
      ← full_minus_free,← he,neg_mul,mul_neg,mul_sub]
    abel
  · simp [h]

end FTOD.EndWindow.Upper
