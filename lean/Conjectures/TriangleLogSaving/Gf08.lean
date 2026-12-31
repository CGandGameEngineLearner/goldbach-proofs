import Conjectures.TriangleLogSaving.Gf08.Foundation

section
open Finset
open scoped Classical
noncomputable section
namespace GF8

structure Frame (r : ℕ) where
  D : ℤ
  pos : 0 < D
  bdP : ∀ p ∈ P r, -D ≤ p ∧ p ≤ D
  bdE : ∀ e ∈ E r, -D ≤ e ∧ e ≤ D

def frame (r : ℕ) : Frame r :=
  let U := P r ∪ E r
  let d := ((U.sup Int.natAbs : ℕ) : ℤ) + 1
  have hb (z : ℤ) (hz : z ∈ U) : -d ≤ z ∧ z ≤ d := by
    have h0 : z.natAbs ≤ U.sup Int.natAbs := le_sup (f := Int.natAbs) hz
    dsimp only [d]
    omega
  ⟨d, by dsimp only [d]; omega,
    fun p hp => hb p (mem_union_left _ hp), fun p hp => hb p (mem_union_right _ hp)⟩

def ink (U : Finset ℕ) (x : ℕ) : ℝ := if x ∈ U then 1 else 0

lemma liftInj {T : Finset ℤ} {a : ℤ} (ht : ∀ z ∈ T, 0 ≤ a+z) :
    Set.InjOn (fun z => (a+z).toNat) (↑T : Set ℤ) := by
  intro z hz y hy e
  have h₁ := ht z hz
  have h₂ := ht y hy
  dsimp only at e
  omega

namespace Frame
variable {r : ℕ} (F : Frame r)
def K := 2*F.D
def S := 10*F.D
def n := (24*F.D).toNat
def L := natLift F.K (P r)
def R := natLift (F.K+2*F.S) (P r)
def mid (z : ℤ) := (F.K+F.S+z).toNat
def lift (T : Finset ℤ) := natLift (F.K+F.S) T
def U := F.lift (E r)
def row (a : Fin 3) := F.lift (W r a)
def pull (w : ℕ → ℝ) (z : ℤ) := if z ∈ E r then w (F.mid z) else 0
def push (v : ℤ → ℝ) (x : ℕ) := v (x-F.K-F.S)
def M (d x : ℕ) :=
  ((F.L.filter fun p => Nat.dist p x = d).card : ℝ) -
  ((F.R.filter fun p => Nat.dist p x = d).card : ℝ)
def Valid (w : ℕ → ℝ) : Prop :=
  (∀ x ∈ F.U, 0 ≤ w x ∧ w x ≤ 1) ∧
  ∀ d ∈ Icc 1 F.n, ∑ x ∈ F.U, F.M d x * w x = 0
def Legal (Y : Finset ℕ) : Prop :=
  Y ⊆ F.U ∧ ∀ d ∈ Icc 1 F.n, ∑ x ∈ Y, F.M d x = 0
def fam := F.U.powerset.filter fun Y => Y.Nonempty ∧ F.Legal Y
def Pack (s : Finset ℕ → ℝ) : Prop :=
  (∀ Y ∈ F.fam, 0 ≤ s Y) ∧
  ∀ x ∈ F.U, (∑ Y ∈ F.fam, if x ∈ Y then s Y else 0) ≤ 1
def value (B : Finset ℕ) (s : Finset ℕ → ℝ) :=
  ∑ Y ∈ F.fam, s Y * ((Y ∩ B).card : ℝ)
def val (B : Finset ℕ) (w : ℕ → ℝ) := ∑ x ∈ F.U ∩ B, w x

lemma hp (p : ℤ) (h : p ∈ P r) : 0 ≤ F.K+p := by
  have := F.bdP p h
  have := F.pos
  unfold K
  omega

lemma hq (p : ℤ) (h : p ∈ P r) : 0 ≤ F.K+2*F.S+p := by
  have := F.bdP p h
  have := F.pos
  unfold K S
  omega

lemma he (e : ℤ) (h : e ∈ E r) : 0 ≤ F.K+F.S+e := by
  have := F.bdE e h
  have := F.pos
  unfold K S
  omega

lemma cast_mid {z : ℤ} (hz : z ∈ E r) : (F.mid z : ℤ) = F.K+F.S+z :=
  Int.toNat_of_nonneg (F.he z hz)

lemma mem_U {z : ℤ} (hz : z ∈ E r) : F.mid z ∈ F.U :=
  mem_image.mpr ⟨z,hz,rfl⟩

lemma mem_lift {T : Finset ℤ} (ht : T ⊆ E r) {z : ℤ} (hz : z ∈ E r) :
    F.mid z ∈ F.lift T ↔ z ∈ T := by
  constructor
  · intro e
    obtain ⟨p,hp,he⟩ := mem_image.mp e
    rwa [← liftInj F.he (ht hp) hz he]
  · intro h
    exact mem_image.mpr ⟨z,h,rfl⟩

lemma mem_row (a : Fin 3) {z : ℤ} (hz : z ∈ E r) :
    F.mid z ∈ F.row a ↔ z ∈ W r a :=
  F.mem_lift (Budget.sub_WE r a) hz

lemma lift_sub {T : Finset ℤ} (ht : T ⊆ E r) : F.lift T ⊆ F.U :=
  image_mono _ ht

lemma pull_mid (w : ℕ → ℝ) {z : ℤ} (hz : z ∈ E r) : F.pull w z = w (F.mid z) :=
  ite_eq_left hz

lemma pull_push (v : ℤ → ℝ) (hv : ∀ z ∉ E r, v z = 0) : F.pull (F.push v) = v := by
  funext z
  by_cases hz : z ∈ E r
  · rw [F.pull_mid _ hz, push, F.cast_mid hz]
    congr 1
    ring
  · simp [pull,hz,hv z hz]

lemma pull_ink {T : Finset ℤ} (ht : T ⊆ E r) : F.pull (ink (F.lift T)) = ind T := by
  funext z
  by_cases hz : z ∈ E r
  · rw [F.pull_mid _ hz]
    simp only [ink,ind,F.mem_lift ht hz]
  · simp [pull,hz,ind,show z ∉ T from fun h => hz (ht h)]

lemma card_L : F.L.card = r := by
  unfold L natLift
  rw [card_image_iff.mpr (liftInj F.hp), P_card]

end Frame
end GF8
end
end

section
open Finset
namespace GF8.Frame

lemma placement {r : ℕ} (F : Frame r) (hr : 1000 ≤ r) :
    F.L ∪ F.R ∪ F.U ⊆ Finset.Icc 0 F.n ∧ F.L.Nonempty ∧
    Disjoint F.L F.R ∧ Disjoint (F.L ∪ F.R) F.U ∧
    (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ,
      (∃ p ∈ F.L, z = (p:ℤ)+s) ↔ ∃ q ∈ F.R, z = (q:ℤ)) ∧
    (∀ d : ℕ, 0 < d → (F.L.filter fun p => p+d ∈ F.L).card ≤ 160) := by
  have hd := F.pos
  have hl (x : ℕ) (hx : x ∈ F.L) : (x:ℤ) ≤ 3*F.D := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [Int.toNat_of_nonneg (F.hp p hp)]
    have := F.bdP _ hp
    unfold K
    omega
  have hq (x : ℕ) (hx : x ∈ F.R) : 21*F.D ≤ (x:ℤ) ∧ (x:ℤ) ≤ 23*F.D := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [Int.toNat_of_nonneg (F.hq p hp)]
    have := F.bdP _ hp
    unfold K S
    omega
  have hu (x : ℕ) (hx : x ∈ F.U) : 11*F.D ≤ (x:ℤ) ∧ (x:ℤ) ≤ 13*F.D := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [Int.toNat_of_nonneg (F.he p hp)]
    have := F.bdE _ hp
    unfold K S
    omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    refine mem_Icc.mpr ⟨Nat.zero_le _,?_⟩
    unfold n
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · have := hl _ h
        omega
      · have := hq _ h
        omega
    · have := hu _ h
      omega
  · rw [←card_pos,F.card_L]
    omega
  · refine disjoint_left.mpr ?_
    intro x hx hy
    have := hl x hx
    have := hq x hy
    omega
  · refine disjoint_left.mpr ?_
    intro x hx hy
    have := hu x hy
    rcases mem_union.mp hx with h|h
    · have := hl x h
      omega
    · have := hq x h
      omega
  · refine ⟨2*F.S,by unfold S; omega,?_⟩
    intro z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      refine ⟨_,mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
      rw [Int.toNat_of_nonneg (F.hp p hp),Int.toNat_of_nonneg (F.hq p hp)]
      omega
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      refine ⟨_,mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
      rw [Int.toNat_of_nonneg (F.hp p hp),Int.toNat_of_nonneg (F.hq p hp)]
      omega
  intro d hd'
  let T := (P r).filter fun p => p+(d:ℤ) ∈ P r
  have hs : (F.L.filter fun p => p+d ∈ F.L) ⊆ T.image (fun p => (F.K+p).toNat) := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq',e⟩ := mem_image.mp hy
    have hp₀ := F.hp _ hp
    have hq₀ := F.hp _ hq'
    have e' : p+(d:ℤ) = q := by omega
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by rwa [e']⟩,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (thin r (d:=(d:ℤ)) (by omega)))

end GF8.Frame
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8.Frame
variable {r : ℕ} (F : Frame r)

lemma hist (a y : ℤ) (d : ℕ) (w : ℕ → ℝ) (ha : ∀ p ∈ P r, 0 ≤ a + p)
    (hd : ∀ p ∈ P r, ∀ z ∈ E r,
      Nat.dist (a+p).toNat (F.mid z) = d ↔ z = y+p) :
    (∑ x ∈ F.U, (((natLift a (P r)).filter fun p => Nat.dist p x = d).card : ℝ) * w x) =
      ∑ p ∈ P r, F.pull w (y+p) := by
  unfold U lift natLift
  rw [sum_image (liftInj F.he)]
  simp only [← sum_boole, sum_image (liftInj ha), sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  calc
    _ = ∑ z ∈ E r, if z = y+p then w (F.mid z) else 0 := by
      apply sum_congr rfl
      intro z hz
      exact if_congr (hd p hp z hz) rfl rfl
    _ = _ := sum_ite_eq' (E r) (y+p) (fun z => w (F.mid z))

lemma hist_diff (d : ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ F.U, F.M d x * w x) =
      (∑ p ∈ P r, F.pull w ((d-F.S)+p)) -
      ∑ p ∈ P r, F.pull w (-(d-F.S)+p) := by
  simp only [M,L,R,sub_mul,sum_sub_distrib]
  congr 1
  · apply F.hist _ _ _ _ F.hp
    intro p hp z hz
    have := F.bdP p hp
    have := F.bdE z hz
    have := F.pos
    unfold Nat.dist mid K S
    omega
  · apply F.hist _ _ _ _ F.hq
    intro p hp z hz
    have := F.bdP p hp
    have := F.bdE z hz
    have := F.pos
    unfold Nat.dist mid K S
    omega

lemma corr_iff (w : ℕ → ℝ) :
    (∀ d ∈ Icc 1 F.n, ∑ x ∈ F.U, F.M d x * w x = 0) ↔ Corr r (F.pull w) := by
  constructor
  · intro hh y
    by_cases h : -2*F.D ≤ y ∧ y ≤ 2*F.D
    · have hj : (F.S+y).toNat ∈ Icc 1 F.n := by
        have := F.pos
        rw [mem_Icc]
        unfold n S
        omega
      have ht := hh _ hj
      have hy : ((F.S+y).toNat : ℤ) - F.S = y := by
        have := F.pos
        unfold S
        omega
      rwa [hist_diff, sub_eq_zero, hy] at ht
    · trans (0:ℝ)
      · apply sum_eq_zero
        intro p hp
        have hx : y+p ∉ E r := by
          intro hm
          have := F.bdE _ hm
          have := F.bdP _ hp
          omega
        exact ite_eq_right hx
      · symm
        apply sum_eq_zero
        intro p hp
        have hx : -y+p ∉ E r := by
          intro hm
          have := F.bdE _ hm
          have := F.bdP _ hp
          omega
        exact ite_eq_right hx
  · intro hc d _
    rw [hist_diff, sub_eq_zero]
    exact hc _

lemma ink_sum {Y : Finset ℕ} (hy : Y ⊆ F.U) (d : ℕ) :
    (∑ x ∈ F.U, F.M d x * ink Y x) = ∑ x ∈ Y, F.M d x := by
  simp only [ink,mul_ite,mul_one,mul_zero,← sum_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨And.right,fun h => ⟨hy h,h⟩⟩

lemma legal_iff {Y : Finset ℕ} (hy : Y ⊆ F.U) :
    F.Legal Y ↔ Corr r (F.pull (ink Y)) := by
  rw [← F.corr_iff,Legal]
  simp only [F.ink_sum hy, hy, true_and]

end GF8.Frame
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8.Frame

variable {r N : ℕ} (F : Frame r) {B : Finset ℤ}

lemma val_lift (hb : B ⊆ E r) (w : ℕ → ℝ) :
    F.val (F.lift B) w = ∑ z ∈ B, F.pull w z := by
  rw [val,inter_eq_right.mpr (F.lift_sub hb)]
  unfold lift natLift
  rw [sum_image (liftInj (T:=B) (fun z hz => F.he z (hb hz)))]
  exact sum_congr rfl fun z hz => (F.pull_mid w (hb hz)).symm

lemma row_card (hb : B ⊆ E r) (hs : ∀ a, (∑ z ∈ B, ind (W r a) z) = (N:ℝ)) (a : Fin 3) :
    ((F.row a ∩ F.lift B).card : ℝ) = (N:ℝ) := by
  have hf : (F.lift B).filter (fun x => x ∈ F.row a) = F.row a ∩ F.lift B := by
    ext x
    simp only [mem_filter,mem_inter,and_comm]
  have hp : F.pull (ink (F.row a)) = ind (W r a) := F.pull_ink (Budget.sub_WE r a)
  calc
    _ = F.val (F.lift B) (ink (F.row a)) := by
      rw [val,inter_eq_right.mpr (F.lift_sub hb)]
      simp only [ink,←sum_filter,hf,sum_const,nsmul_eq_mul,mul_one]
    _ = _ := by rw [F.val_lift hb,hp,hs]

lemma row_inj (hr : 1000 ≤ r) : Function.Injective F.row := by
  intro a b e
  apply W_inj hr
  ext z
  by_cases hz : z ∈ E r
  · rw [← F.mem_row a hz,← F.mem_row b hz,e]
  · exact iff_of_false (fun h => hz (Budget.sub_WE r a h)) (fun h => hz (Budget.sub_WE r b h))

lemma row_legal (hr : 1000 ≤ r) (a : Fin 3) : F.Legal (F.row a) := by
  have hs : F.row a ⊆ F.U := F.lift_sub (Budget.sub_WE r a)
  rw [F.legal_iff hs,row,F.pull_ink (Budget.sub_WE r a)]
  exact corr_W hr a

lemma row_mem (hr : 1000 ≤ r) (a : Fin 3) : F.row a ∈ F.fam := by
  have hl := F.row_legal hr a
  obtain ⟨z,hz,_⟩ := meet_center hr a
  exact mem_filter.mpr ⟨mem_powerset.mpr hl.1,⟨F.mid z,mem_image.mpr ⟨z,hz,rfl⟩⟩,hl⟩

lemma all_rows (hr : 1000 ≤ r) : F.fam = Finset.univ.image F.row := by
  ext Y
  constructor
  · intro hm
    obtain ⟨_,⟨x,hx⟩,hl⟩ := mem_filter.mp hm
    have hc := (F.legal_iff hl.1).mp hl
    have hs : ∀ z ∉ E r, F.pull (ink Y) z = 0 := fun _ hn => ite_eq_right hn
    have hb (z : ℤ) : F.pull (ink Y) z = 0 ∨ F.pull (ink Y) z = 1 := by
      unfold pull ink
      split_ifs <;> simp
    have hn : ∃ z, F.pull (ink Y) z ≠ 0 := by
      obtain ⟨z,hz,he⟩ := mem_image.mp (hl.1 hx)
      change F.mid z = x at he
      exact ⟨z,by rw [F.pull_mid _ hz,he,ink,ite_eq_left hx]; exact one_ne_zero⟩
    obtain ⟨a,ha⟩ := classify hr _ hs hc hb hn
    refine mem_image.mpr ⟨a,mem_univ _,?_⟩
    ext y
    by_cases hy : y ∈ F.U
    · obtain ⟨z,hz,he⟩ := mem_image.mp hy
      change F.mid z = y at he
      have h := congrFun ha z
      rw [F.pull_mid _ hz,he] at h
      rw [←he,F.mem_row a hz,he]
      unfold ink ind at h
      split_ifs at h <;> simp_all only [iff_self,one_ne_zero,zero_ne_one]
    · exact iff_of_false (fun h => hy ((F.row_legal hr a).1 h)) (fun h => hy (hl.1 h))
  · intro hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    exact F.row_mem hr a

end GF8.Frame
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8.Frame

variable {r N : ℕ} (F : Frame r) {B : Finset ℤ}

def center := F.push fun z => (1/2 : ℝ) * cen r z

lemma center_mid (z : ℤ) (hz : z ∈ E r) :
    F.center (F.K+F.S+z).toNat = (1/2 : ℝ)*cen r z := by
  change F.center (F.mid z) = _
  rw [center,push,F.cast_mid hz]
  congr 2
  ring

lemma center_pull : F.pull F.center = fun z => (1/2:ℝ) * cen r z := by
  apply F.pull_push
  intro z hz
  have hp : z ∉ C r h := fun hz' => hz (mem_union_left _ (mem_union_left _ hz'))
  have hn : z ∉ C r (-h) := fun hz' => hz (mem_union_left _ (mem_union_right _ hz'))
  simp [cen,ind,hp,hn]

lemma center_valid : F.Valid F.center := by
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [F.center_mid z hz]
    unfold cen ind
    split_ifs <;> norm_num
  · rw [F.corr_iff, F.center_pull]
    intro y
    simp only [← Finset.mul_sum]
    rw [corr_cen r y]

lemma value_center (hcen : (∑ z ∈ B, cen r z) = 20*(N:ℝ)) :
    (∑ z ∈ B, F.pull F.center z) = 10*(N:ℝ) := by
  rw [F.center_pull]
  rw [← Finset.mul_sum, hcen]
  ring

lemma expand_value (hcen : (∑ z ∈ B, cen r z) = 20*(N:ℝ))
    (hrow : ∀ a, (∑ z ∈ B, ind (W r a) z) = (N:ℝ))
    (x : ℝ) (f : Fin 3 → ℝ) :
    (∑ z ∈ B, expand r x f z) = (20*x + f 0 + f 1 + f 2)*(N:ℝ) := by
  unfold expand
  rw [sum_add_distrib,← Finset.mul_sum,hcen,sum_comm]
  simp only [← Finset.mul_sum,hrow, Fin.sum_univ_three]
  ring

lemma center_constr (hr : 1000 ≤ r) (x : ℝ) (f : Fin 3 → ℝ)
    (hf : ∀ a, 0 ≤ f a) (he : ∀ z ∈ E r, expand r x f z ≤ 1) (a : Fin 3) :
    2*x + f a ≤ 1 := by
  obtain ⟨z,hz,hp,hm⟩ := meet_center hr a
  have h1 := he z (Budget.sub_WE r a hz)
  have h2 : f a ≤ ∑ b : Fin 3, f b * ind (W r b) z := by
    have h3 (b : Fin 3) (_ : b ∈ (univ : Finset (Fin 3))) :
        0 ≤ f b * ind (W r b) z := by
      exact mul_nonneg (hf b) (by unfold ind; split <;> norm_num)
    have h4 := single_le_sum h3 (mem_univ a)
    simpa only [ind,hz,ite_true,mul_one] using h4
  unfold expand at h1
  have hz2 : cen r z = 2 := by norm_num [cen,ind,hp,hm]
  rw [hz2] at h1
  linarith only [h1,h2]

lemma value_bound (hr : 1000 ≤ r) (hcen : (∑ z ∈ B, cen r z) = 20*(N:ℝ))
    (hrow : ∀ a, (∑ z ∈ B, ind (W r a) z) = (N:ℝ))
    (w : ℕ → ℝ) (hw : F.Valid w) :
    (∑ z ∈ B, F.pull w z) ≤ 10*(N:ℝ) := by
  have hc := (F.corr_iff w).mp hw.2
  obtain ⟨x,f,he,_,hrd⟩ := recover hr (F.pull w) (fun _ hz => ite_eq_right hz) hc
  have hbd (z : ℤ) (hz : z ∈ E r) : 0 ≤ F.pull w z ∧ F.pull w z ≤ 1 := by
    rw [F.pull_mid w hz]
    exact hw.1 _ (F.mem_U hz)
  have hf (a : Fin 3) : 0 ≤ f a := by
    obtain ⟨z,hz,eq⟩ := hrd a
    rw [eq]
    exact (hbd z hz).1
  have he' (z : ℤ) (hz : z ∈ E r) : expand r x f z ≤ 1 := by
    rw [← he]
    exact (hbd z hz).2
  have ht := center_constr hr x f hf he'
  rw [funext he,expand_value hcen hrow]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht 0, ht 1, ht 2, hf 0]) (by positivity)

end GF8.Frame
end
end

section
open Finset
namespace GF8.Frame

lemma pack_opt {r N : ℕ} (F : Frame r) (hr : 1000 ≤ r) (B : Finset ℕ)
    (hfam : F.fam = Finset.univ.image F.row) (hinj : Function.Injective F.row)
    (hnum : ∀ a, ((F.row a ∩ B).card:ℝ) = (N:ℝ)) :
    (∃ z, F.Pack z ∧ F.value B z = 3*(N:ℝ)/2) ∧
    (∀ z, F.Pack z → F.value B z ≤ 3*(N:ℝ)/2) := by
  have hv (z : Finset ℕ → ℝ) :
      F.value B z = (z (F.row 0) + z (F.row 1) + z (F.row 2)) * (N:ℝ) := by
    rw [value,hfam,sum_image hinj.injOn,Fin.sum_univ_three,hnum,hnum,hnum]
    ring
  constructor
  · refine ⟨fun _ => 1/2, ⟨fun _ _ => by norm_num,?_⟩,by rw [hv]; ring⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    change (∑ Y ∈ F.fam, if F.mid u ∈ Y then (1/2 : ℝ) else 0) ≤ 1
    rw [hfam,sum_image hinj.injOn,Fin.sum_univ_three]
    simp only [F.mem_row 0 hu,F.mem_row 1 hu,F.mem_row 2 hu]
    split_ifs with h0 h1 h2
    · exact False.elim (no_triple hr h0 h1 h2)
    all_goals norm_num
  · intro z hz
    have mem (a : Fin 3) : F.row a ∈ F.fam := by
      rw [hfam]
      exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
    have pair (a b : Fin 3) (hne : a ≠ b) : z (F.row a) + z (F.row b) ≤ 1 := by
      obtain ⟨u,ha,hb⟩ := meet_W hr a b
      have hu := Budget.sub_WE r a ha
      have sub : ({F.row a,F.row b} : Finset (Finset ℕ)) ⊆ F.fam :=
        insert_subset_iff.mpr ⟨mem a,singleton_subset_iff.mpr (mem b)⟩
      have ht := hz.2 _ (F.mem_U hu)
      apply le_trans _ ht
      have hs := sum_le_sum_of_subset_of_nonneg
        (f := fun Y => if F.mid u ∈ Y then z Y else 0) sub
        (fun Y hY _ => by split; exact hz.1 Y hY; exact le_rfl)
      rw [sum_pair (hinj.ne hne),ite_eq_left ((F.mem_row a hu).mpr ha),
        ite_eq_left ((F.mem_row b hu).mpr hb)] at hs
      exact hs
    have hc : z (F.row 0) + z (F.row 1) + z (F.row 2) ≤ 3/2 := by
      linarith [pair 0 1 (by decide),pair 1 2 (by decide),pair 0 2 (by decide)]
    rw [hv]
    exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)).trans_eq (by ring)

end GF8.Frame
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8.Frame
variable {r N : ℕ} (F : Frame r) {B : Finset ℤ}

lemma member_row (hr : 1000 ≤ r) {Y : Finset ℕ} (hy : Y ∈ F.fam) :
    ∃ a, F.row a = Y := by
  rw [F.all_rows hr] at hy
  obtain ⟨a,_,ha⟩ := mem_image.mp hy
  exact ⟨a,ha⟩

lemma fam_count (hr : 1000 ≤ r) : F.fam.card = 3 := by
  rw [F.all_rows hr,card_image_of_injective _ (F.row_inj hr),card_univ,Fintype.card_fin]

lemma integral_bound (hr : 1000 ≤ r)
    (hnum : ∀ a, ((F.row a ∩ F.lift B).card : ℝ) = (N:ℝ))
    (Y : Finset ℕ) (hy : F.Legal Y) :
    ((Y ∩ F.lift B).card : ℝ) ≤ (N:ℝ) := by
  by_cases hn : Y.Nonempty
  · obtain ⟨a,rfl⟩ := F.member_row hr (Y := Y)
      (mem_filter.mpr ⟨mem_powerset.mpr hy.1,hn,hy⟩)
    exact le_of_eq (hnum a)
  · simp [not_nonempty_iff_eq_empty.mp hn]

lemma gaps (he : r = 1000*N) :
    (1/2000:ℝ)*F.L.card ≤ 10*(N:ℝ) - 3*(N:ℝ)/2 ∧
    (1/2000:ℝ)*F.L.card ≤ 3*(N:ℝ)/2 - (N:ℝ) := by
  rw [F.card_L,he]
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α := ℝ) N]
  · exact le_of_eq (by ring)

end GF8.Frame
end
end

open GF8 Finset
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 680 in
theorem Conjectures.TriangleLogSaving.Gf08 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ n : ℕ, ∃ P Q E B : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n ∧
 P.Nonempty ∧ Disjoint P Q ∧ Disjoint (P ∪ Q) E ∧ (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) ∧
(∀ d : ℕ, 0 < d → (P.filter fun p => p+d ∈ P).card ≤ 160) ∧
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let one := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
let pair := fun w : ℕ → ℝ =>
 ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
   ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
   ∀ z : ℤ, 2 * ext w z = ind Pz (z-j) + ind Pz (z-k)
let fam := E.powerset.filter fun W => W.Nonempty ∧ legal W
let cost := fun (S : Fin 4 → Finset ℕ) (b : ℕ) =>
 ∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧ (∑ i, (g i).support.card) ≤ b ∧
   ∀ z : ℤ, (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) = 0
let tables := fun (S : Fin 4 → Finset ℕ) =>
 S 3 = P ∧ S 0 ∈ fam ∧ S 1 ∈ fam ∧ S 2 ∈ fam ∧ S 0 ≠ S 1 ∧ S 1 ≠ S 2 ∧ S 0 ≠ S 2
let r : ℝ := P.card
m ≤ P.card ∧
 ∃ f t i : ℝ, opt E f t i ∧ c*r ≤ f-t ∧ c*r ≤ t-i ∧
 (∃ w, valid w ∧ val w = f ∧ pair w) ∧
 fam.card = 3 ∧ (∀ W ∈ fam, ∃ C a, rep (one W) C a) ∧
(∀ W ∈ fam, ∀ X Y : ℤ →₀ ℝ, X ≠ 0 → X.support ⊆ Pz → Y.support ⊆ Ez →
 (∀ z : ℤ, (∑ j ∈ W, X (z-(j:ℤ))) = ∑ j ∈ P, Y (z-(j:ℤ))) →
 P.card < X.support.card^2) ∧
∃ S, tables S ∧ ∀ b : ℕ, cost S b → c*r ≤ b) := by
  classical
  refine ⟨1/2000, by norm_num, ?_⟩
  intro m
  let N := m+1
  obtain ⟨r,hsize⟩ : ∃ r, r = 1000*N := ⟨_,rfl⟩
  have hn : 1 ≤ N := by unfold N; omega
  have hr : 1000 ≤ r := by omega
  obtain ⟨F⟩ : Nonempty (Frame r) := ⟨frame r⟩
  obtain ⟨B,hb,hcen,hs⟩ := score hn hsize
  obtain ⟨hI,hL,hLR,hU,hQ,hd⟩ := F.placement hr
  refine ⟨F.n,F.L,F.R,F.U,F.lift B,hI,hL,hLR,hU,hQ,hd,?_⟩
  intro M J opt valid val legal one cv ind Pz Ez ext rep tr pair fam cost tables size
  have hcast : Pz = F.L.image (fun x : ℕ => (x : ℤ)) := by ext z; simp [Pz]
  have hcastE : Ez = F.U.image (fun x : ℕ => (x : ℤ)) := by ext z; simp [Ez]
  have hfm : fam = F.fam := by
    ext Y
    simp only [fam,Frame.fam,mem_filter]
    rfl
  simp only [tables,hfm]
  have hx := F.row_card hb hs
  have hinj := F.row_inj hr
  have hpack := F.pack_opt hr (F.lift B) (F.all_rows hr) hinj hx
  have hmid : F.val (F.lift B) F.center = 10*(N:ℝ) := by
    rw [F.val_lift hb]
    exact F.value_center hcen
  have hgap := F.gaps hsize
  refine ⟨?_, 10*(N:ℝ),3*(N:ℝ)/2,(N:ℝ),?_,hgap.1,hgap.2,
    ⟨F.center,F.center_valid,hmid,?_⟩,F.fam_count hr,?_,?_,?_⟩
  · rw [F.card_L]
    unfold N at hsize
    omega
  · dsimp only [opt]
    dsimp only [fam,legal] at hfm
    rw [hfm]
    refine ⟨⟨F.center,F.center_valid,hmid⟩,?_,hpack.1,hpack.2,
      ⟨F.row 0,F.row_legal hr 0,hx 0⟩,F.integral_bound hr hx⟩
    intro w hw
    change F.val (F.lift B) w ≤ _
    rw [F.val_lift hb]
    exact F.value_bound hr hcen hs w hw
  · simp only [pair,ext,tr,hcast,hcastE]
    exact Budget.pair_center hr (translates hr) F.K F.S F.hp F.he F.center F.center_mid
  · intro Y hy
    obtain ⟨a,rfl⟩ := F.member_row hr (Y := Y) hy
    simp only [rep,ext,hcast,hcastE]
    exact Budget.rep_one (W_conv hr) F.K F.S F.hp F.he a
  · intro Y hy
    obtain ⟨a,rfl⟩ := F.member_row hr (Y := Y) hy
    rw [hcast,hcastE]
    exact Budget.x_bound hr pt_inj (holes_disj hr) (W_conv hr) double_t (A_t hr)
      (fun j _ hi => A_arc hr j hi) F.K F.S F.hp F.he a
  · refine ⟨Budget.tabs r F.K F.S,?_,?_⟩
    · exact ⟨rfl,F.row_mem hr 0,F.row_mem hr 1,F.row_mem hr 2,
        hinj.ne (show (0 : Fin 3) ≠ 1 by decide),hinj.ne (show (1 : Fin 3) ≠ 2 by decide),
        hinj.ne (show (0 : Fin 3) ≠ 2 by decide)⟩
    · exact Budget.cost_bound hr (W_conv hr) (fun a _ hi => A_arc hr a hi)
        F.K F.S F.hp F.he
