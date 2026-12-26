import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletSolo
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletDataPilot
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletDataRoot
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletDataSpan
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletGate
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletJoint
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletLens
-- SPDX-License-Identifier: Apache-2.0

/- YfSeries -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Trial

theorem series : Series := by
  constructor
  · intro z
    cases z with
    | center => exact solo_check h0p_range h0_ok
    | first =>
      exact Excluded.join (solo_check h46p_range h46_ok)
        (Excluded.join (solo_check h79p_range h79_ok) (solo_check h11p_range h11_ok))
    | second =>
      exact Excluded.join (solo_check h56p_range h56_ok)
        (Excluded.join (solo_check h64p_range h64_ok)
          (Excluded.join (solo_check h65p_range h65_ok)
            (Excluded.join (solo_check h66p_range h66_ok) (solo_check h21p_range h21_ok))))
  · intro z
    cases z with
    | center => exact solo_check h6p_range h6_ok
    | first => exact solo_check h16p_range h16_ok
    | second => exact solo_check h83p_range h83_ok
  · intro z
    cases z with
    | center => exact solo_check h7p_range h7_ok
    | first => exact solo_check h17p_range h17_ok
    | second =>
      exact Excluded.shrink (solo_check h92p_range h92_ok)
        (by decide) (by decide) (by decide) (by decide)

theorem single : Lotus.Violet.IrisDual.Single := series.single

end
end Linnik2.VioletLedger
end

namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet Lotus.Violet.IrisDual
variable {z : Zone} {p q : Plot} {L : List Form} {a : Form}

def Refutation (z : Zone) (p q : Plot) (L : List Form) : Prop :=
  ∀ x : Point, Register.Sound (Band.seen z p q x) (twin z p q) →
    All (Band.seen z p q x) L → False

theorem gate_check {n k : Nat} (h : (gateBook z p q L).check n k = true) :
    Refutation z p q L := by
  intro x w u
  have g : Register.Sound (Band.seen z p q x) ((twin z p q).extend L) :=
    ⟨w.cut.append u,w.energy,w.gram⟩
  exact (g.valid (Band.mapped z p q x)).reject (Band.open_box z p q x) h

theorem Refutation.split (lo : Refutation z p q (-a :: L))
    (hi : Refutation z p q (a :: L)) : Refutation z p q L := by
  intro x w u
  rcases le_total (a.read (Band.seen z p q x) 0) 0 with h | h
  · apply lo x w
    intro b hb
    rcases List.mem_cons.mp hb with rfl | t
    · rw [Form.opp]
      exact neg_nonneg.mpr h
    exact u b t
  apply hi x w
  intro b hb
  rcases List.mem_cons.mp hb with rfl | t
  · exact h
  exact u b t

theorem Refutation.pair (hp : p.Safe z) (hq : q.Safe z) (h₀ : Refutation z p q []) :
    ExcludedPair z p.toCell q.toCell := by
  intro D hD hz o t r r' E F T v hv hr h₁ h₂ C B
  obtain ⟨w,H⟩ := coupled hD E F T
  obtain ⟨d,hd,u,l,g,a,M⟩ := H.disk
  have P := E.base.crown.profile
  have Q := F.base.crown.profile
  have A := Plot.fits hp C P
  have R := Plot.fits hq B Q
  let j := PairDisk.patch u l
  let x := point D v o t r r' (parts w j)
  let y := Band.seen z p q x
  have c : Base.AtRow y D v := Band.row_seen p q hD hz at_point hv hr.le
  have h : Stem.Reads y o r 10 := Band.stem_seen (Or.inl ⟨rfl,rfl⟩) left_point A hD hz E rfl c.x
  have f : Stem.Reads y t r' 24 := Band.stem_seen (Or.inr ⟨rfl,rfl⟩) right_point R hD hz F rfl c.x
  have i : AtWire y w j := Band.wire_seen wire_point H hD hz E F (PairDisk.size M P Q)
  have th : Stem.price D o v .pair true ≤ Lupin.duty D o := h₁
  have tf : Stem.price D t v .pair false ≤ Lupin.duty D t := h₂.le
  have hj : All y [dec 1000001-Stem.pick 10-Stem.pick 24] := by
    simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      Form.minus,Form.decimal,Stem.rd_pick h c,Stem.rd_pick f c]
    linarith only [T.pair.selected]
  have W : Register.Sound y (twin z p q) :=
    ⟨(((((Base.cut_ok c hD hz hv hr.le .pair).append (Stem.tests_ok h c hD hz E hp A th)).append
      (Stem.tests_ok f c hD hz F hq R tf)).append (Joint.pairCuts_ok h f c i H hD E F T.pair)).append
      (PairDisk.diskCuts_ok h f c i M)).append hj,Base.rd_energy c hD,
      ((((Base.gram_ok c hD).append (Stem.matrices_ok h c hD E)).append (Stem.matrices_ok f c hD F)).append
      (Joint.pairGrams_ok h f c i H hD P Q)).append (PairDisk.diskGrams_ok h f c i M P Q)⟩
  exact h₀ x W (by simp [All])

end
end Linnik2.VioletLedger

namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet Lotus.Violet.IrisDual
variable {z : Zone} {p q : Plot} {L : List Form} {c b : Cell} {K : Bed → Prop}

def Slice (K : Bed → Prop) (z : Zone) (c b : Cell) :=
  ∀ D : Bed, K D → D.Legal → Zone.Right D z → ∀ (o t : Leaf) (r r' : ℝ),
    Layer D o r → Layer D t r' → Two D o t r r' 1.1 → ∀ v : ℝ,
    0 ≤ v → v < Lupin.rate D → Lupin.rate D-(1-Z D o 1.1)*v ≤ Lupin.duty D o →
    Z D t 1.1*v < Lupin.duty D t → c.Has o → b.Has t → False

theorem Refutation.onSlice (hp : p.Safe z) (hq : q.Safe z) (h₀ : Refutation z p q L)
    (hK : ∀ (D : Bed) (v : ℝ) (y : Point), Base.AtRow y D v → K D → All y L) :
    Slice K z p.toCell q.toCell := by
  intro D hk hD hz o t r r' E F T v hv hr h₁ h₂ C B
  obtain ⟨w,H⟩ := coupled hD E F T
  obtain ⟨d,hd,u,l,g,a,M⟩ := H.disk
  have P := E.base.crown.profile
  have Q := F.base.crown.profile
  have A := Plot.fits hp C P
  have R := Plot.fits hq B Q
  let j := PairDisk.patch u l
  let x := point D v o t r r' (parts w j)
  let y := Band.seen z p q x
  have c : Base.AtRow y D v := Band.row_seen p q hD hz at_point hv hr.le
  have h : Stem.Reads y o r 10 := Band.stem_seen (Or.inl ⟨rfl,rfl⟩) left_point A hD hz E rfl c.x
  have f : Stem.Reads y t r' 24 := Band.stem_seen (Or.inr ⟨rfl,rfl⟩) right_point R hD hz F rfl c.x
  have i : AtWire y w j := Band.wire_seen wire_point H hD hz E F (PairDisk.size M P Q)
  have th : Stem.price D o v .pair true ≤ Lupin.duty D o := h₁
  have tf : Stem.price D t v .pair false ≤ Lupin.duty D t := h₂.le
  have hj : All y [dec 1000001-Stem.pick 10-Stem.pick 24] := by
    simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      Form.minus,Form.decimal,Stem.rd_pick h c,Stem.rd_pick f c]
    linarith only [T.pair.selected]
  have W : Register.Sound y (twin z p q) :=
    ⟨(((((Base.cut_ok c hD hz hv hr.le .pair).append (Stem.tests_ok h c hD hz E hp A th)).append
      (Stem.tests_ok f c hD hz F hq R tf)).append (Joint.pairCuts_ok h f c i H hD E F T.pair)).append
      (PairDisk.diskCuts_ok h f c i M)).append hj,Base.rd_energy c hD,
      ((((Base.gram_ok c hD).append (Stem.matrices_ok h c hD E)).append (Stem.matrices_ok f c hD F)).append
      (Joint.pairGrams_ok h f c i H hD P Q)).append (PairDisk.diskGrams_ok h f c i M P Q)⟩
  exact h₀ x W (hK D v y c hk)


def load (D : Bed) := D.U + scaled 265625 * D.x + scaled 687500 * D.delta^2

lemma load_read {D : Bed} {y : Point} {v : ℝ} (h : Base.AtRow y D v) :
    bandCost.read y 0 = load D := by
  simp only [bandCost,load,Form.plus,Form.prod,Form.scale_read,Base.u,Base.x,Base.dd,
    Form.id_read,h.u,h.x,h.dd]

def Under (n : ℕ) (D : Bed) := load D ≤ scaled n
def Over (n : ℕ) (D : Bed) := scaled n ≤ load D

lemma under_part {n : ℕ} (hp : p.Safe z) (hq : q.Safe z)
    (h : Refutation z p q [-(bandCost - dec n)]) :
    Slice (Under n) z p.toCell q.toCell := by
  apply h.onSlice hp hq
  intro D v y u hD
  simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    Form.opp,Form.minus,Form.scale_read,load_read u]
  exact neg_nonneg.mpr (sub_nonpos.mpr hD)

lemma over_part {n : ℕ} (hp : p.Safe z) (hq : q.Safe z)
    (h : Refutation z p q [bandCost - dec n]) :
    Slice (Over n) z p.toCell q.toCell := by
  apply h.onSlice hp hq
  intro D v y u hD
  simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    Form.minus,Form.scale_read,load_read u]
  exact sub_nonneg.mpr hD

lemma Slice.unrestricted (h : ExcludedPair z c b) : Slice K z c b :=
  fun D _ => h D

lemma Slice.combine {m n : ℕ} (u : Slice (Under m) z c b) (l : Slice (Over n) z c b)
    (h : n ≤ m) : ExcludedPair z c b := by
  intro D
  rcases le_total (load D) (scaled m) with H | H
  · exact u D H
  exact l D ((ExcludedPair.scale h).trans H)

namespace Slice
variable {a d e s t : ℕ}

lemma fst (h : Slice K z ⟨a,d,s,t⟩ b) (l : Slice K z ⟨d,e,s,t⟩ b) :
    Slice K z ⟨a,e,s,t⟩ b := by
  intro D hK hD hz o u r r' E F T v hv hr h₁ h₂ C B
  rcases le_total o.m (scaled d) with K|K
  · exact h D hK hD hz o u r r' E F T v hv hr h₁ h₂ ⟨C.lo,K,C.vl,C.vh⟩ B
  exact l D hK hD hz o u r r' E F T v hv hr h₁ h₂ ⟨K,C.hi,C.vl,C.vh⟩ B

lemma snd (h : Slice K z c ⟨a,d,s,t⟩) (l : Slice K z c ⟨d,e,s,t⟩) :
    Slice K z c ⟨a,e,s,t⟩ := by
  intro D hK hD hz o u r r' E F T v hv hr h₁ h₂ C B
  rcases le_total u.m (scaled d) with K|K
  · exact h D hK hD hz o u r r' E F T v hv hr h₁ h₂ C ⟨B.lo,K,B.vl,B.vh⟩
  exact l D hK hD hz o u r r' E F T v hv hr h₁ h₂ C ⟨K,B.hi,B.vl,B.vh⟩

lemma shrink {a' e' s' t' c₁ c₂ b₁ b₂ : ℕ} (h : Slice K z ⟨a,e,c₁,c₂⟩ ⟨s,t,b₁,b₂⟩)
    (ha : a ≤ a') (he : e' ≤ e) (hs : s ≤ s') (ht : t' ≤ t) :
    Slice K z ⟨a',e',c₁,c₂⟩ ⟨s',t',b₁,b₂⟩ := by
  intro D hK hD hz o u r r' E F T v hv hr h₁ h₂ C B
  exact h D hK hD hz o u r r' E F T v hv hr h₁ h₂
    ⟨(ExcludedPair.scale ha).trans C.lo,C.hi.trans (ExcludedPair.scale he),C.vl,C.vh⟩
    ⟨(ExcludedPair.scale hs).trans B.lo,B.hi.trans (ExcludedPair.scale ht),B.vl,B.vh⟩

end Slice
end
end Linnik2.VioletLedger

namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet Lotus.Violet.IrisDual
variable {z : Zone} {p : Plot} {b : Cell} {L : List Form} {K : Bed → Prop} {n k : ℕ}

lemma left_slice (hp : p.Safe z)
    (hk : (((solo z .high p).extend L).stock (Band.axis z p p)).check n k = true)
    (hK : ∀ (D : Bed) (y : Point), Base.AtRow y D 0 → K D → All y L) :
    Slice K z p.toCell b := by
  intro D e hD hz o u r s E _ _ v _ hv h₁ _ C _
  have w : Stem.price D o 0 .high true ≤ Lupin.duty D o := by
    change Z D o 1.1 * Lupin.rate D ≤ _
    have hx := sub_nonneg.mpr (pick_range E.base).2
    linarith only [h₁,mul_le_mul_of_nonneg_left hv.le hx]
  have F := Plot.fits hp C E.base.crown.profile
  let a := point D 0 o o r r []
  let y := Band.seen z p p a
  have hr := (Lupin.positive hD).le
  have d : Base.AtRow y D 0 := Band.row_seen p p hD hz at_point le_rfl hr
  have h : Stem.Reads y o r 10 := Band.stem_seen (Or.inl ⟨rfl,rfl⟩) left_point F hD hz E rfl d.x
  have g : Register.Sound y ((solo z .high p).extend L) :=
    ⟨((Base.cut_ok d hD hz le_rfl hr .high).append (Stem.tests_ok h d hD hz E hp F w)).append
        (hK D y d e), Base.rd_energy d hD, (Base.gram_ok d hD).append (Stem.matrices_ok h d hD E)⟩
  exact (g.valid (Band.mapped z p p a)).reject (Band.open_box z p p a) hk

lemma left_under {m : ℕ} (hp : p.Safe z)
    (hk : (((solo z .high p).extend [-(bandCost-dec m)]).stock (Band.axis z p p)).check n k = true) :
    Slice (Under m) z p.toCell b := by
  apply left_slice hp hk
  intro D y u hD
  simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    Form.opp,Form.minus,Form.scale_read,load_read u]
  exact neg_nonneg.mpr (sub_nonpos.mpr hD)

lemma left_over {m : ℕ} (hp : p.Safe z)
    (hk : (((solo z .high p).extend [bandCost-dec m]).stock (Band.axis z p p)).check n k = true) :
    Slice (Over m) z p.toCell b := by
  apply left_slice hp hk
  intro D y u hD
  simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    Form.minus,Form.scale_read,load_read u]
  exact sub_nonneg.mpr hD

end
end Linnik2.VioletLedger

namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet Lotus.Violet.IrisDual

namespace Narrow
structure Limits (f : Factors) (D : Bed) (v : ℝ) : Prop where
  d : (f.a.d:ℝ) * |D.delta| ≤ scaled 6000000
  x : (f.b.d:ℝ) * |D.x| ≤ scaled 28000000
  l : (f.c.d:ℝ) * |D.l| ≤ scaled 5300000
  b : (f.c.d:ℝ) * |D.B| ≤ scaled 10200000
  e : (f.c.d:ℝ) * |D.P| ≤ scaled 7000000
  c : (f.b.d:ℝ) * |D.C| ≤ scaled 738000000
  q : (f.b.d:ℝ) * |D.Q| ≤ scaled 308000000
  u : (f.b.d:ℝ) * |D.U| ≤ scaled 7200000
  r : (d20.d:ℝ) * |v| ≤ scaled 12000000

variable {D : Bed} {v : ℝ} {n : ℕ} {p q : Plot} {x : Point}

set_option maxHeartbeats 3400000 in
lemma limits (hD : D.Legal) (hv : 0 ≤ v) (hr : v ≤ Lupin.rate D)
    (hn : n ≤ 800000) (h : Under n D) : Limits (select n) D v := by
  have hd := sq_nonneg D.delta
  have hl := hD.inner.corr
  have hx := (sq_nonneg _).trans hl
  have hu := hD.inner.charge
  have hb := sq_nonneg D.B
  have hp := sq_nonneg D.P
  have hc := hD.c
  have hq := hD.q
  have he := hD.sum
  have ht := h.trans (ExcludedPair.scale hn)
  norm_num [load,scaled] at ht
  have h1 : D.delta ≤ 6/5 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hu,hx,ht]
  have h2 : D.l ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hu,hd,ht,hl]
  have hr' : (d20.d:ℝ) * |v| ≤ scaled 12000000 := by
    rw [abs_of_nonneg hv]
    norm_num [d20,scaled]
    unfold Lupin.rate Lupin.high Lupin.low at hr
    rcases le_max_iff.mp hr with hr|hr <;> linarith only [hr,h1,h2,ht,hu,hd,hx]
  have H : ∀ (a : ℕ), n ≤ a → load D ≤ scaled a :=
    fun _ ha => h.trans (ExcludedPair.scale ha)
  unfold select
  split
  next h₀ =>
    have h₃ := H 300000 h₀
    norm_num [load,scaled] at h₃
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hr'⟩
    all_goals
      try simp only [abs_of_nonneg hx,abs_of_nonneg hc,abs_of_nonneg hq,abs_of_nonneg hu]
      norm_num [light,eight,d20,d4,scaled]
      first
      | linarith only [h₃,hx,hu,hd,he,hb,hp,hc,hq]
      | apply le_of_sq_le_sq _ (by norm_num)
        simp only [mul_pow,sq_abs]
        linarith only [h₃,hx,hl,hu,hd,he,hb,hp,hc,hq]
  split
  next h₀ =>
    have h₃ := H 480000 h₀
    norm_num [load,scaled] at h₃
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hr'⟩
    all_goals
      try simp only [abs_of_nonneg hx,abs_of_nonneg hc,abs_of_nonneg hq,abs_of_nonneg hu]
      norm_num [medium,d6s,fourteen,d3,scaled]
      first
      | linarith only [h₃,hx,hu,hd,he,hb,hp,hc,hq]
      | apply le_of_sq_le_sq _ (by norm_num)
        simp only [mul_pow,sq_abs]
        linarith only [h₃,hx,hl,hu,hd,he,hb,hp,hc,hq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hr'⟩
  all_goals
    try simp only [abs_of_nonneg hx,abs_of_nonneg hc,abs_of_nonneg hq,abs_of_nonneg hu]
    norm_num [broad,five,eight,d2,scaled]
    first
    | linarith only [ht,hx,hu,hd,he,hb,hp,hc,hq]
    | apply le_of_sq_le_sq _ (by norm_num)
      simp only [mul_pow,sq_abs]
      linarith only [ht,hx,hl,hu,hd,he,hb,hp,hc,hq]

def zoom (f : Factors) (e : Point) : Point :=
  fun i => if i < 10 then ((f.atIndex i).d:ℝ)*e i else e i
lemma mapped (f : Factors) (p q : Plot) (x : Point) :
    Models (zoom f (Band.xval .second p q x)) (Band.seen .second p q x) (axis f p q) := by
  let y := Band.xval .second p q x
  have M : Models (zoom f y) (zoom f y) Band.atoms := by
    intro i
    unfold Band.atoms
    split
    next h => exact Holds.atom h
    next h =>
      rw [show zoom f y i = 0 by rw [zoom,ite_eq_right (by omega : ¬ i < 10)]
                                 exact ite_eq_right h]
      exact Holds.zero
  intro j
  apply Form.holds
  intro i
  change Holds (zoom f y) (atoms f i) (y i)
  unfold atoms
  split
  next hi =>
    have E : (↑((f.atIndex i).d):ℝ) ≠ 0 := by
      have e := (f.atIndex i).exact
      intro eq
      have ex := Nat.cast_eq_zero.mp eq
      rw [ex,mul_zero] at e
      exact Holds.unit_pos.ne (by exact_mod_cast e)
    have V := Form.holds M 0 (Form.inv (f.atIndex i)*Form.id i)
    have e : (Form.inv (f.atIndex i)*Form.id i).read (zoom f y) 0 = y i := by
      rw [Form.prod,Form.inv,Form.frac_read,Form.id_read,zoom,ite_eq_left hi]
      rw [←mul_assoc,div_mul_cancel₀ _ E,Nat.cast_one,one_mul]
    rw [e] at V
    exact V
  next hi =>
    have V := M i
    rw [show zoom f y i = y i from ite_eq_right hi] at V
    exact V


lemma coordinate {i k : ℕ} {f : Factors} {a : ℝ}
    (hi : i < 10) (hw : Band.width .second p q i = scaled k)
    (ho : Band.origin .second p q i = 0) (hk : 0 < k)
    (he : (Band.raw .second p q i).read (Band.xval .second p q x) 0 = a)
    (ha : ((f.atIndex i).d:ℝ) * |a| ≤ scaled k) :
    |zoom f (Band.xval .second p q x) i| ≤ 1 := by
  rw [Band.unscaled,ho,zero_add,hw] at he
  have h : 0 < scaled k := by unfold scaled; positivity
  rw [zoom,ite_eq_left hi,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [←he,abs_mul,abs_of_pos h,mul_left_comm] at ha
  exact le_of_mul_le_mul_left (by rwa [mul_one]) h

lemma free {f : Factors} (h : Base.AtRow (Band.seen .second p q x) D v)
    (R : Limits f D v) : Free (zoom f (Band.xval .second p q x)) := by
  intro i
  have W := Band.open_box .second p q x i
  by_cases hi : i < 10
  · interval_cases i
    · exact coordinate (k:=6000000) (by decide) rfl rfl (by decide) h.d R.d
    · rw [zoom,ite_eq_left (by decide : 1 < 10)]
      change |((1:ℕ):ℝ) * _| ≤ 1
      rwa [Nat.cast_one,one_mul]
    · exact coordinate (k:=28000000) (by decide) rfl rfl (by decide) h.x R.x
    · exact coordinate (k:=5300000) (by decide) rfl rfl (by decide) h.l R.l
    · exact coordinate (k:=10200000) (by decide) rfl rfl (by decide) h.b R.b
    · exact coordinate (k:=7000000) (by decide) rfl rfl (by decide) h.e R.e
    · exact coordinate (k:=738000000) (by decide) rfl rfl (by decide) h.c R.c
    · exact coordinate (k:=308000000) (by decide) rfl rfl (by decide) h.f R.q
    · exact coordinate (k:=7200000) (by decide) rfl rfl (by decide) h.u R.u
    · exact coordinate (k:=12000000) (by decide) rfl rfl (by decide) h.r R.r
  rwa [zoom,ite_eq_right hi]

lemma check {s k : ℕ} (hn : n ≤ 800000) (hp : p.Safe .second) (hq : q.Safe .second)
    (hh : (book n p q).check s k = true) : Slice (Under n) .second p.toCell q.toCell := by
  intro D hk hD hz o t r r' E F T v hv hr h₁ h₂ C B
  obtain ⟨w,H⟩ := coupled hD E F T
  obtain ⟨d,hd,u,l,g,a,M⟩ := H.disk
  have P := E.base.crown.profile
  have Q := F.base.crown.profile
  have A := Plot.fits hp C P
  have R := Plot.fits hq B Q
  let j := PairDisk.patch u l
  let x := point D v o t r r' (parts w j)
  let y := Band.seen .second p q x
  have c : Base.AtRow y D v := Band.row_seen p q hD hz at_point hv hr.le
  have h : Stem.Reads y o r 10 := Band.stem_seen (Or.inl ⟨rfl,rfl⟩) left_point A hD hz E rfl c.x
  have f : Stem.Reads y t r' 24 := Band.stem_seen (Or.inr ⟨rfl,rfl⟩) right_point R hD hz F rfl c.x
  have i : AtWire y w j := Band.wire_seen wire_point H hD hz E F (PairDisk.size M P Q)
  have th : Stem.price D o v .pair true ≤ Lupin.duty D o := h₁
  have tf : Stem.price D t v .pair false ≤ Lupin.duty D t := h₂.le
  have hj : All y [dec 1000001-Stem.pick 10-Stem.pick 24] := by
    simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      Form.minus,Form.decimal,Stem.rd_pick h c,Stem.rd_pick f c]
    linarith only [T.pair.selected]
  have W : Register.Sound y (twin .second p q) :=
    ⟨(((((Base.cut_ok c hD hz hv hr.le .pair).append (Stem.tests_ok h c hD hz E hp A th)).append
      (Stem.tests_ok f c hD hz F hq R tf)).append (Joint.pairCuts_ok h f c i H hD E F T.pair)).append
      (PairDisk.diskCuts_ok h f c i M)).append hj,Base.rd_energy c hD,
      ((((Base.gram_ok c hD).append (Stem.matrices_ok h c hD E)).append (Stem.matrices_ok f c hD F)).append
      (Joint.pairGrams_ok h f c i H hD P Q)).append (PairDisk.diskGrams_ok h f c i M P Q)⟩
  have J : All y [-(bandCost-dec n)] := by
    simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      Form.opp,Form.minus,Form.scale_read,load_read c]
    exact neg_nonneg.mpr (sub_nonpos.mpr hk)
  have g' : Register.Sound y ((twin .second p q).extend [-(bandCost-dec n)]) :=
    ⟨W.cut.append J,W.energy,W.gram⟩
  have R := limits hD hv hr.le hn hk
  exact (g'.valid (mapped (select n) p q x)).reject (free c R) hh

end Narrow
end
end Linnik2.VioletLedger

namespace Linnik2.VioletLedger.Narrow
noncomputable section
open Lotus.Violet Lotus.Violet.IrisDual
variable {p q : Plot} {n : ℕ}

lemma middle {s k m : ℕ} (hn : n ≤ 800000) (hp : p.Safe .second) (hq : q.Safe .second)
    (hh : (((twin .second p q).extend [-(bandCost-dec n),bandCost-dec m]).stock (axis (select n) p q)).check s k = true) : Slice (fun D => Under n D ∧ Over m D) .second p.toCell q.toCell := by
  intro D hk hD hz o t r r' E F T v hv hr h₁ h₂ C B
  obtain ⟨w,H⟩ := coupled hD E F T
  obtain ⟨d,hd,u,l,g,a,M⟩ := H.disk
  have P := E.base.crown.profile
  have Q := F.base.crown.profile
  have A := Plot.fits hp C P
  have R := Plot.fits hq B Q
  let j := PairDisk.patch u l
  let x := point D v o t r r' (parts w j)
  let y := Band.seen .second p q x
  have c : Base.AtRow y D v := Band.row_seen p q hD hz at_point hv hr.le
  have h : Stem.Reads y o r 10 := Band.stem_seen (Or.inl ⟨rfl,rfl⟩) left_point A hD hz E rfl c.x
  have f : Stem.Reads y t r' 24 := Band.stem_seen (Or.inr ⟨rfl,rfl⟩) right_point R hD hz F rfl c.x
  have i : AtWire y w j := Band.wire_seen wire_point H hD hz E F (PairDisk.size M P Q)
  have th : Stem.price D o v .pair true ≤ Lupin.duty D o := h₁
  have tf : Stem.price D t v .pair false ≤ Lupin.duty D t := h₂.le
  have hj : All y [dec 1000001-Stem.pick 10-Stem.pick 24] := by
    simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      Form.minus,Form.decimal,Stem.rd_pick h c,Stem.rd_pick f c]
    linarith only [T.pair.selected]
  have W : Register.Sound y (twin .second p q) :=
    ⟨(((((Base.cut_ok c hD hz hv hr.le .pair).append (Stem.tests_ok h c hD hz E hp A th)).append
      (Stem.tests_ok f c hD hz F hq R tf)).append (Joint.pairCuts_ok h f c i H hD E F T.pair)).append
      (PairDisk.diskCuts_ok h f c i M)).append hj,Base.rd_energy c hD,
      ((((Base.gram_ok c hD).append (Stem.matrices_ok h c hD E)).append (Stem.matrices_ok f c hD F)).append
      (Joint.pairGrams_ok h f c i H hD P Q)).append (PairDisk.diskGrams_ok h f c i M P Q)⟩
  have J : All y [-(bandCost-dec n),bandCost-dec m] := by
    simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      Form.opp,Form.minus,Form.scale_read,load_read c]
    exact ⟨neg_nonneg.mpr (sub_nonpos.mpr hk.1),sub_nonneg.mpr hk.2⟩
  have g' : Register.Sound y ((twin .second p q).extend [-(bandCost-dec n),bandCost-dec m]) :=
    ⟨W.cut.append J,W.energy,W.gram⟩
  have R := limits hD hv hr.le hn hk.1
  exact (g'.valid (mapped (select n) p q x)).reject (free c R) hh


lemma three {m : ℕ} {b c : Cell}
    (u : Slice (Under m) .second b c)
    (t : Slice (fun D => Under n D ∧ Over m D) .second b c)
    (l : Slice (Over n) .second b c) :
    ExcludedPair .second b c := by
  intro D
  rcases le_total (load D) (scaled m) with h|h
  · exact u D h
  rcases le_total (load D) (scaled n) with g|g
  · exact t D ⟨g,h⟩
  exact l D g

end
end Linnik2.VioletLedger.Narrow
