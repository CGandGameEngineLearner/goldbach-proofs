import Conjectures.TriangleLogSaving.Ov02.Defs
import Conjectures.TriangleLogSaving.Ov03.Base
import Conjectures.TriangleLogSaving.Ov03.Extras
import Conjectures.TriangleLogSaving.Ou01.Support

namespace PA4
open PairErasure Finset OV2 OV03
open scoped Classical
noncomputable section

abbrev W := Fin 171 → ℝ
def extD (w : W) (x : ℕ) : ℝ := if h : x < 171 then w ⟨x,h⟩ else 0
def dv (x y : ℕ → ℝ) : W := fun i => x i.val - y i.val
def rd (C : Finset ℕ) : W →ₗ[ℝ] ℝ where
  toFun w := obs C (extD w)
  map_add' u v := by
    unfold obs
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    simp only [extD, dite_eq_left (show x < 171 from mem_range.mp hx), Pi.add_apply]
    split <;> ring
  map_smul' a w := by
    simp only [obs,RingHom.id_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    simp only [extD, dite_eq_left (show x < 171 from mem_range.mp hx), Pi.smul_apply,smul_eq_mul]
    split <;> ring

def ev (i : ℕ) := rd (row i)
def raw (G : Rows) : Set W :=
  {d | ∃ x y : ℕ → ℝ, Pos x ∧ Pos y ∧ same G x y ∧ ∀ i : Fin 171, d i = x i.val - y i.val}
def space (G : Rows) := Submodule.span ℝ (raw G)
def fixed (b : ℕ) := space (insert (OU02.winner b) M)
def joint := Submodule.span ℝ {d : W | ∃ C ∈ OU02.fixes, d ∈ space (insert C M)}
def exactOn (s : Finset ℕ) (d : W) : Prop := ∀ i ∈ I, ev i d ≠ 0 ↔ i ∈ s
def has (S : Submodule ℝ W) (s : Finset ℕ) : Prop := ∃ d ∈ S, exactOn s d
def pair (p : ℕ × ℕ) : Finset ℕ := {p.1,p.2}
def triple (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1,t.2.1,t.2.2}
def olds : List (Finset ℕ) := OV03.pairs.map pair ++ OV03.triples.map triple
def cores : List (Finset ℕ) := OV03.shared.map triple
def parts (b : ℕ) : List (Finset ℕ) := cores ++ (fresh (OU02.winner b)).map pair

lemma read_dv (C : Finset ℕ) (x y : ℕ → ℝ) :
    rd C (dv x y) = obs C x - obs C y := by
  change obs C (extD (dv x y)) = _
  unfold obs
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [extD, dite_eq_left (show i < 171 from mem_range.mp hi), dv]
  split <;> ring

lemma rel (w : W) {a : ℕ} (ha : a ∈ checks) :
    ∑ i ∈ I, (z a i : ℝ) * ev i w = 0 := relation (extD w) ha

lemma ext_zero {w : W} (h : ∀ i ∈ I, ev i w = 0) : w = 0 := by
  have hh := full_rank (d := extD w) h
  ext i
  simpa only [extD,dite_eq_left i.isLt, Pi.zero_apply, Fin.eta] using hh i.val (mem_range.mpr i.isLt)

end
end PA4
