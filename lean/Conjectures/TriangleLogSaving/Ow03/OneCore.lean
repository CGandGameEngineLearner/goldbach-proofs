import Conjectures.TriangleLogSaving.Ow03.Fast
import Conjectures.TriangleLogSaving.Ow03.Pack
import Conjectures.TriangleLogSaving.Ow03.Probes
import Conjectures.TriangleLogSaving.Ow03.Free

namespace OW03
open PairErasure Finset OV01 OV03 OW02

namespace One

/- a is the changed repair. The other two repairs, b and c, are
   ordered, and all three belong to a surviving triple. -/
def valid (a b c : ℕ) : Bool :=
  if a < b then good a b c else if a < c then decide (b < a) && good b a c
  else decide (c < a) && good b c a

def Checked : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → edge i j = true →
  ∀ a < 42, hit (w a) (i,j) = true →
  ∀ b c : ℕ, b < c → c < 42 → valid a b c = true →
  ∀ e ∈ I, e ≠ i → e ≠ j →
    det3 u p q i j e ≠ 0 ∨ det3 u p (fastR b) i j e ≠ 0 ∨
    det3 u (fastR b) (fastR c) i j e ≠ 0

private theorem last_zero {a b c d f g h l m x y z : ℝ}
    (hn : (d*l-f*h)*c - (a*l-b*h)*g + (a*f-b*d)*m ≠ 0)
    (r : a*x+b*y+c*z = 0) (s : d*x+f*y+g*z = 0) (t : h*x+l*y+m*z = 0) :
    z = 0 := by
  apply (mul_eq_zero.mp
    (show ((d*l-f*h)*c - (a*l-b*h)*g + (a*f-b*d)*m)*z = 0 from ?_)).resolve_left hn
  linear_combination (d*l-f*h)*r - (a*l-b*h)*s + (a*f-b*d)*t

set_option maxRecDepth 8192 in
private theorem eliminated {v : ℕ → ℝ} {i j e : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (he : e ∈ I) (ij : i ≠ j) (ei : e ≠ i) (ej : e ≠ j)
    (off : ∀ t ∈ I, t ≠ i → t ≠ j → t ≠ e → lin v t = 0)
    {X Y Z : Vec} (m : det3 X Y Z i j e ≠ 0)
    (hx : ∑ t ∈ I, (X t : ℝ) * lin v t = 0)
    (hy : ∑ t ∈ I, (Y t : ℝ) * lin v t = 0)
    (hz : ∑ t ∈ I, (Z t : ℝ) * lin v t = 0) : lin v e = 0 := by
  have restrict (f : Vec) (h : ∑ t ∈ I, (f t : ℝ) * lin v t = 0) :
      (f i : ℝ) * lin v i + (f j : ℝ) * lin v j + (f e : ℝ) * lin v e = 0 := by
    have sub : ({i,j,e} : Finset ℕ) ⊆ I := by
      simpa [insert_subset_iff] using And.intro hi (And.intro hj he)
    rw [← sum_subset sub (by
      intro t ht no
      simp only [mem_insert,mem_singleton,not_or] at no
      rw [off t ht no.1 no.2.1 no.2.2,mul_zero]),
      sum_insert (by simp [ij,ei.symm]),sum_pair ej.symm,←add_assoc] at h
    exact h
  apply last_zero _ (restrict _ hx) (restrict _ hy) (restrict _ hz)
  unfold det3 det2 at m
  exact_mod_cast m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem ordered (chk : Checked) {a b c i j e : ℕ} (ha : a < 42)
    (bc : b < c) (hc : c < 42) (ok : valid a b c = true) (hi : i ∈ I) (hj : j ∈ I)
    (he : e ∈ I) (ij : i < j) (ed : edge i j = true) (v : ℕ → ℝ)
    (off : ∀ t ∈ I, t ≠ i → t ≠ j → t ≠ e → lin v t = 0)
    (h : hit (w a) (i,j) = true) (ob : obs (w b) v = 0) (oc : obs (w c) v = 0) :
    ∀ t ∈ I, lin v t = 0 := by
  have hb := bc.trans hc
  have rest (t : ℕ) (ht : t ∈ I) (ti : t ≠ i) (tj : t ≠ j) : lin v t = 0 := by
    by_cases te : t = e
    · subst t
      rcases chk i hi j hj ij ed a ha h b c bc hc ok e he ti tj with m|m|m
      · exact eliminated hi hj he ij.ne ti tj off m (orth_u v) (orth_p v) (orth_q v)
      · exact eliminated hi hj he ij.ne ti tj off m (orth_u v) (orth_p v) (orth_fastR hb ob)
      · exact eliminated hi hj he ij.ne ti tj off m (orth_u v) (orth_fastR hb ob) (orth_fastR hc oc)
    exact off t ht ti tj te
  have pair : ({row i,row j} : Rows) ∈ (insert (w b) M).powersetCard 2 :=
    mem_powersetCard.mpr ⟨by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_insert_of_mem (mem_image_of_mem _ hi),mem_insert_of_mem (mem_image_of_mem _ hj)⟩,
      card_pair (fun eq => ij.ne (inj hi hj eq))⟩
  have zero : ∀ x ∈ D, v x = 0 := by
    apply fix_double (fix_mem (mem_range.mpr hb)) _ pair v
    intro U hU
    obtain ⟨hu,no⟩ := mem_sdiff.mp hU
    rcases mem_insert.mp hu with rfl|old
    · exact ob
    obtain ⟨t,ht,rfl⟩ := mem_image.mp old
    exact rest t ht (fun h => no (by rw [h]; exact mem_insert_self _ _))
      (fun h => no (by rw [h]; exact mem_insert_of_mem (mem_singleton_self _)))
  intro t _
  change obs (row t) v = 0
  exact sum_eq_zero fun x hx => by rw [zero x hx]; simp

set_option maxRecDepth 8192 in
private theorem apply_checked (chk : Checked) {a b c i j e : ℕ} (ha : a < 42)
    (bc : b < c) (hc : c < 42) (ok : valid a b c = true) (hi : i ∈ I) (hj : j ∈ I)
    (he : e ∈ I) (ij : i ≠ j) (ed : edge i j = true) (v : ℕ → ℝ)
    (off : ∀ t ∈ I, t ≠ i → t ≠ j → t ≠ e → lin v t = 0)
    (h : hit (w a) (i,j) = true) (ob : obs (w b) v = 0) (oc : obs (w c) v = 0) :
    ∀ t ∈ I, lin v t = 0 := by
  rcases lt_or_gt_of_ne ij with lt|gt
  · exact ordered chk ha bc hc ok hi hj he lt ed v off h ob oc
  apply ordered chk ha bc hc ok hj hi he gt _ v (fun t ht tj ti => off t ht ti tj) _ ob oc
  · simpa only [edge,Nat.and_comm,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm] using ed
  · simpa only [hit,Bool.and_comm] using h

set_option maxRecDepth 8192 in
theorem conclude (chk : Checked) {b c d i j e : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42)
    (ok : good b c d = true) (hi : i ∈ I) (hj : j ∈ I) (he : e ∈ I) (ij : i ≠ j)
    (ed : edge i j = true) (u : ℕ → ℝ)
    (off : ∀ q ∈ I, q ≠ i → q ≠ j → q ≠ e → lin u q = 0)
    (h : (hit (OU02.winner b) (i,j) = true ∧ obs (OU02.winner c) u = 0 ∧ obs (OU02.winner d) u = 0) ∨
      (hit (OU02.winner c) (i,j) = true ∧ obs (OU02.winner b) u = 0 ∧ obs (OU02.winner d) u = 0) ∨
      (hit (OU02.winner d) (i,j) = true ∧ obs (OU02.winner b) u = 0 ∧ obs (OU02.winner c) u = 0)) :
    ∀ q ∈ I, lin u q = 0 := by
  rcases h with ⟨h,x,y⟩|⟨h,x,y⟩|⟨h,x,y⟩
  · exact apply_checked chk (bc.trans (cd.trans hd)) cd hd
      (by rwa [valid,ite_eq_left bc]) hi hj he ij ed u off h x y
  · exact apply_checked chk (cd.trans hd) (bc.trans cd) hd
      (by rwa [valid,ite_eq_right bc.not_gt,ite_eq_left cd,decide_eq_true bc,Bool.true_and]) hi hj he ij ed u off h x y
  · exact apply_checked chk hd bc (cd.trans hd)
      (by rwa [valid,ite_eq_right (bc.trans cd).not_gt,ite_eq_right cd.not_gt,decide_eq_true cd,Bool.true_and]) hi hj he ij ed u off h x y

/- The three probes alone often certify every erasure. If they do
   not, append first one unchanged reading and then both. -/
def enough (i j t : ℕ) := (tags i j j &&& t) == tags i j j

def first (i j : ℕ) := mask3 u p q i j
def second (i j b : ℕ) := first i j ||| mask3 u p (fastR b) i j
def third (i j b c : ℕ) := second i j b ||| mask3 u (fastR b) (fastR c) i j

def accept (i j a : ℕ) : Bool :=
  enough i j (first i j) ||
  (List.range 42).all fun b =>
    enough i j (second i j b) ||
    (List.range 42).all fun c =>
      !(decide (b < c) && valid a b c) || enough i j (third i j b c)

def scan (i : ℕ) : Bool :=
  (List.range 181).all fun j =>
    !(decide (i < j) && edge i j) ||
    (List.range 42).all fun a => !hit (w a) (i,j) || accept i j a

def chunk (lo hi : ℕ) : Prop := ∀ i ∈ Ico lo hi, scan i = true
instance (lo hi : ℕ) : Decidable (chunk lo hi) := by unfold chunk; infer_instance

end One
end OW03
