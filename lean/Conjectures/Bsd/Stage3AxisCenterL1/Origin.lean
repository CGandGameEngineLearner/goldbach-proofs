import Mathlib
import Conjectures.Bsd.Stage3AxisCenterL1.Section

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof

open Filter CategoryTheory
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.SeedC03 (RP NF Abs)
open Curve
open scoped Classical

variable {E : Curve}

lemma unit_price (r : RP) (D : ℕ) :
    kCost r 1 * archLoss r (Real.exp (0 * (D : ℝ)^2)) = 1 := by
  cases r with
  | none => simp [kCost, archLoss]
  | some p =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    simp [kCost, archLoss]

def Bit (x : KB) : Prop := x = 0 ∨ x = 1

lemma bit_pow {x : KB} (h : Bit x) (n : ℕ) : Bit (x ^ n) := by
  rcases h with h|h
  · cases n <;> simp [Bit, h]
  · simp [Bit, h]

lemma bit_def {s : (Ec.world E).Fn} (h : Bit (atO s)) :
    (origin E).isOver ⊥ s := by
  change atO s ∈ (⊥ : NF)
  rcases h with h|h
  · rw [h]; exact zero_mem _
  · rw [h]; exact one_mem _

lemma bit_size {s : (Ec.world E).Fn} (h : Bit (atO s))
    (d : HMat ℕ) (D : ℕ) {r : RP} (v : Abs r) :
    LineLE (origin E) (Ec.dLine E D d) v s
      (kCost r 1 * archLoss r (Real.exp (0 * (D : ℝ)^2))) := by
  rw [unit_price]
  intro R x
  change max (v.abs (atO s)) (if s x = 0 then (0:ℝ) else 1) ≤ 1
  apply max_le
  · rcases h with h|h <;> simp [h]
  · split <;> norm_num

lemma bit_adm {d : HMat ℕ} {s : LitMult E} (hd : d.Allowed)
    (hm : ∀ᶠ D in divFilter, s D ∈ (Ec.dLine E D d).sects)
    (hb : ∀ᶠ D in divFilter, Bit (atO (s D))) :
    Adm (origin E) d s := by
  refine ⟨0, hd, hm, ⟨⊥, hb.mono (fun _ h => bit_def h)⟩, 1, Nat.one_pos, ?_⟩
  filter_upwards [hb] with D h
  exact fun {_} v => bit_size h d D v

lemma unit_adm (E : Curve) : Adm (origin E) 0 1 := by
  apply bit_adm HMat.Graded.zero
  · refine Eventually.of_forall fun D => ?_
    rw [Ec.dLine, Ec.wLine, smul_zero, Curve.width_zero]
    exact Line.one_mem
  · exact Eventually.of_forall fun _ => Or.inr rfl

lemma canonO (P : Line (Ec.world E)) :
    P.canon 0 (R := LR.self KB) 0 = 1 :=
  P.canon_basepoint (0 : pt KB ⟶ Ec.world E) (R := LR.self KB) ()

lemma pullO (B : QMat ℕ ℕ) (W : HMat ℕ) (s : (Ec.world E).Fn) :
    atO (E.widthPull kbI color color W B s) = atO s := by
  rw [atO, Curve.widthPull, Line.cpull_apply, canonO,
    (E.lin_additive kbI color color B).map_zero, one_mul] <;> rfl

lemma pullNO (n : ℕ) (W : HMat ℕ) (s : (Ec.world E).Fn) :
    atO (E.widthPullN kbI color W n s) = atO s := by
  rw [atO, Curve.widthPullN, Line.cpull_apply, canonO, Hom.nsmul_apply,
    Space.id_apply, smul_zero, one_mul] <;> rfl

lemma stable_origin {a : ℕ} (s : LitMult E) : Stable (origin E) a s := by
  constructor
  · intro w F
    refine Eventually.of_forall fun D => ?_
    change atO (s D) ∈ F → atO (E.widthPull kbI color color _ (matrix w) (s D)) ∈ F
    rw [pullO]
    exact fun h => h
  · intro w
    refine Eventually.of_forall fun D => ?_
    intro r v b h R x
    let B := matrix w
    let W := D^2 • center a
    let y := E.lin kbI color color B x
    have hz : E.widthPull kbI color color W B (s D) x = 0 ↔ s D y = 0 :=
      Line.cpull_apply_zero_iff ..
    have hp := h y
    change max (v.abs (atO (s D))) (if s D y = 0 then (0:ℝ) else 1) ≤ b at hp
    change max (v.abs (atO (E.widthPull kbI color color W B (s D))))
      (if E.widthPull kbI color color W B (s D) x = 0 then (0:ℝ) else 1) ≤ b
    simp only [pullO, hz]
    exact hp

variable (T : Tower) [T.Bridge] [T.Levels] [T.Laws] (a D : ℕ)

lemma repO (hD : 0 < D) (i : Bool) :
    Bit (atO (rep (canonical T) (center a) (pencil T a i) D)) := by
  change Bit (atO (T.levelSection D (dbl (center a)) (pencil T a i)))
  rw [dbl_eq]
  cases i
  · change Bit (atO (T.levelSection D _ (T.sx 0 ^ depth a)))
    rw [T.levelSection_pow hD (T.sx_level hD 0)]
    change Bit ((T.levelSection D _ (T.sx 0) ^ depth a : (Ec.world T.E).Fn)
      (R := LR.self KB) 0)
    rw [Fn.pow_apply]
    apply bit_pow
    change Bit (atO (T.levelSection D ((2:ℕ) • HMat.diagId {0}) (T.sx 0)))
    rw [T.levelSection_sx_eq hD 0, pullNO, atO, Hom.comap_apply,
      (T.E.axis_additive KB color 0).map_zero]
    exact Or.inr rfl
  · change Bit (atO (T.levelSection D _ ((T.sz 0 ^ 2)^depth a)))
    rw [T.levelSection_pow hD (T.pow_level hD (T.sz_level hD 0) 2),
      T.levelSection_pow hD (T.sz_level hD 0)]
    change Bit (((T.levelSection D _ (T.sz 0) ^ 2)^depth a : (Ec.world T.E).Fn)
      (R := LR.self KB) 0)
    rw [Fn.pow_apply, Fn.pow_apply]
    apply bit_pow
    apply bit_pow
    change Bit (atO (T.levelSection D (.diagId {0}) (T.sz 0)))
    rw [T.levelSection_sz_eq hD 0, pullNO, atO, Hom.comap_apply,
      (T.E.axis_additive KB color 0).map_zero]
    exact Or.inl rfl

lemma halvesO (ha : 0 < a) (hD : 0 < D) (i : Bool) :
    Bit (atO (halves T a (origin T.E) i D)) := by
  let x : Ec.world T.E (LR.self KB) := 0
  have hx : Tube T.E a D x := by
    have hp : 0 < 4 * a * D^2 := by positivity
    rw [Tube, Ec.projE, show x = 0 from rfl, (T.E.axisAt_additive KB .E color 0).map_zero]
    simp [hp.ne']
  have hf : commonFactor a D T (origin T.E) x = 1 := by
    rw [commonFactor, Hom.comap_apply, proj0, show x = 0 from rfl,
      (T.E.axis_additive KB color 0).map_zero]
    have hscale : L.scale T.E (origin T.E) (halfIndex a D) = 1 := by
      change ((1 : ℕ) : KB) ^ (2 * halfIndex a D) = 1
      rw [Nat.cast_one, one_pow]
    rw [divisor, hscale, inv_one, one_smul]
    exact (Fn.pow_apply (X := T.E.X KB) (R := LR.self KB)
      (T.E.sx KB) 0 (halfIndex a D)).trans (one_pow _)
  have h := split_axis a D T (origin T.E) hD i x hx
  rw [hf, mul_one] at h
  change Bit (halves T a (origin T.E) i D x)
  rw [← h]
  exact repO T a D hD i

lemma bounds (ha : 0 < a) : CenterBounds T a (origin T.E) := by
  constructor
  · intro i
    exact ⟨⊥, divFilter.eventually_pos.mono fun D hD => bit_def (halvesO T a D ha hD i)⟩
  · refine ⟨0, fun i => ⟨1, Nat.one_pos, ?_⟩⟩
    filter_upwards [divFilter.eventually_pos] with D hD
    exact fun {_} v => bit_size (halvesO T a D ha hD i) (center a) D v
  · exact fun i => stable_origin _

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof
end

