import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Goldbach.BsdClosureExportArithEnv

-- Private proof draft: transfer between distinct chosen Hamel projections.
noncomputable section

namespace Conjectures.Bsd.SeedEc.Transfer

abbrev oldBar : Z →+ Z := OAI.NumberTheory.RankCircuits.EC.bar

lemma old_period {z : Z} (h : pr z = 0) : oldBar z = z :=
  OAI.NumberTheory.RankCircuits.EC.bar_period h

lemma new_period {z : Z} (h : pr z = 0) : bar z = z :=
  hamel_exists.some.period z h

lemma up_pr (P : Pt) : pr P.up = P :=
  OAI.NumberTheory.RankCircuits.EC.pr_up P

def deltaBar : Z →+ Z where
  toFun z := bar z - oldBar z
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel

def kerBar : Z →+ Z where
  toFun z := z - oldBar z
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel

lemma delta_period {z : Z} (hz : pr z = 0) : deltaBar z = 0 := by
  change bar z - oldBar z = 0
  rw [new_period hz, old_period hz, sub_self]

lemma ker_period {z : Z} (hz : pr z = 0) : kerBar z = 0 := by
  change z - oldBar z = 0
  rw [old_period hz, sub_self]

def factor (f : Z →+ Z) (hf : ∀ z, pr z = 0 → f z = 0) : Pt →+ Z where
  toFun P := f P.up
  map_zero' := hf _ (up_pr 0)
  map_add' P Q := by
    have h : pr ((P + Q).up - (P.up + Q.up)) = 0 := by
      rw [map_sub,map_add,up_pr,up_pr,up_pr,sub_self]
    have e := hf _ h
    rw [map_sub,map_add,sub_eq_zero] at e
    exact e

lemma factor_on_cover (f : Z →+ Z) (hf : ∀ z, pr z = 0 → f z = 0) (z : Z) :
    factor f hf (pr z) = f z := by
  change f (pr z).up = f z
  have h : pr ((pr z).up - z) = 0 := by
    rw [map_sub,up_pr,sub_self]
  have e := hf _ h
  rwa [map_sub,sub_eq_zero] at e

lemma area_add_left (u v w : Z) : Z.area (u+v) w = Z.area u w + Z.area v w := by
  simp only [Z.area,map_add]; ring

lemma area_add_right (u v w : Z) : Z.area u (v+w) = Z.area u v + Z.area u w := by
  simp only [Z.area,map_add]; ring

def gauge (T : OAI.NumberTheory.RankCircuits.EC.Theta) : Bichar Pt ℂ where
  toFun P Q := T.gauge P Q * turn (Z.area (factor deltaBar (fun _ h => delta_period h) P)
    (factor kerBar (fun _ h => ker_period h) Q))
  nz P Q := mul_ne_zero (T.gauge.ne_zero P Q) (turn_ne _)
  left P Q R := by
    have h : T.gauge (P + Q) R = T.gauge P R * T.gauge Q R := T.gauge.add_left P Q R
    rw [h,map_add,area_add_left,AddChar.map_add_eq_mul]
    ring
  right P Q R := by
    have h : T.gauge P (Q + R) = T.gauge P Q * T.gauge P R := T.gauge.add_right P Q R
    rw [h,map_add,area_add_right,AddChar.map_add_eq_mul]
    ring

def theta (T : OAI.NumberTheory.RankCircuits.EC.Theta) : Theta :=
  ⟨T.tau,T.s,T.sne,gauge T⟩

lemma area_integral {u v : Z} (hu : pr u = 0) (hv : pr v = 0) :
    ∃ i : ℤ, Z.area u v = i := by
  obtain ⟨a,b,rfl⟩ := (pr_eq_zero_iff _).mp hu
  obtain ⟨c,d,rfl⟩ := (pr_eq_zero_iff _).mp hv
  exact ⟨a*d-b*c, by simp [Z.area,Z.u_mk,Z.v_mk]⟩

lemma turn_area_power {u v : Z} {n : ℕ}
    (hu : pr (n • u) = 0) (hv : pr (n • v) = 0) :
    turn (Z.area u v) ^ (n^2*2) = 1 := by
  have h : turn (Z.area (n • u) (n • v)) ^ 2 = 1 :=
    (OAI.NumberTheory.RankCircuits.EC.turn_sq _).mpr (area_integral hu hv)
  have e : Z.area (n • u) (n • v) = (n^2 : ℕ) • Z.area u v := by
    simp only [Z.area,map_nsmul,nsmul_eq_mul,Nat.cast_pow]
    ring
  rwa [e,AddChar.map_nsmul_eq_pow,← pow_mul] at h

end Conjectures.Bsd.SeedEc.Transfer
