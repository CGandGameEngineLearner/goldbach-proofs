import Conjectures.TriangleLogSaving.Eg05.ShiftCount
import Conjectures.TriangleLogSaving.Eg05.Box

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def pair (M a c : ℕ) := (1 ≤ a ∧ a ≤ M) ∧ (1 ≤ c ∧ c ≤ M) ∧ a ≠ c
def active (M : ℕ) (x : Seed) :=
  pair M x.a x.c ∧ pair M x.b x.f ∧ pair M x.d x.h ∧ pair M x.e x.g

def twist {R : Type} (x : Oct R) := x.tr.col
lemma twist4 {R : Type} (x : Oct R) : twist (twist (twist (twist x))) = x := rfl
lemma twist_P (x : Oct ℤ) : (twist x).P = x.Q := by rw [twist,Oct.col_P,Oct.tr_P,neg_neg]
lemma twist_Q (x : Oct ℤ) : (twist x).Q = x.Rr := by rw [twist,Oct.col_Q,Oct.tr_Sg,neg_neg]
lemma twist_R (x : Oct ℤ) : (twist x).Rr = x.Sg := by rw [twist,Oct.col_Rr,Oct.tr_Rr,neg_neg]
lemma twist_S (x : Oct ℤ) : (twist x).Sg = x.P := by rw [twist,Oct.col_Sg,Oct.tr_Q,neg_neg]

lemma twist_wt (x : Seed) : weight (twist x) = weight x := by
  simp only [weight,mass2,stem,load,mass3,twig,twist,Oct.tr,Oct.col]
  ring

variable {M W : ℕ} {V : Box} {x : Seed}

lemma pair.swap {a c : ℕ} (h : pair M a c) : pair M c a := ⟨h.2.1,h.1,Ne.symm h.2.2⟩

lemma active.next (h : active M x) : active M (twist x) :=
  ⟨h.2.1.swap,h.2.2.2,h.1,h.2.2.1.swap⟩

def Fits (V : Box) (M : ℕ) := ∀ x ∈ V.points, active M x

lemma twist_mem : twist x ∈ (twist V).points ↔ x ∈ V.points := Oct.col_mem.trans Oct.tr_mem

lemma Fits.next (h : Fits V M) : Fits (twist V) M := by
  intro y hy
  let x := y.col.tr
  exact (h x (twist_mem.mp hy)).next

abbrev Grid := ℕ × ℕ × Shift × ℤ × ℤ × ℤ

def grid (M : ℕ) : Finset Grid :=
  Icc 1 M ×ˢ Icc 1 M ×ˢ shifts M ×ˢ sym M ×ˢ segment M ×ˢ sym M

def place (x : Seed) : Grid :=
  (x.a,x.c,((x.f:ℤ)-x.b,x.d,x.g),(x.d:ℤ)-x.h,x.b,x.e)

def point (a c : ℕ) (p : Shift) (x y z : ℤ) : Oct ℤ :=
  ⟨a,z,c,p.2.1,x,z+p.1,p.2.2,(p.2.1:ℤ)-y⟩

def readPt (i : Grid) :=
  point i.1 i.2.1 i.2.2.1 i.2.2.2.2.2 i.2.2.2.1 i.2.2.2.2.1

lemma point_form (a c : ℕ) (p : Shift) (x y z : ℤ) :
    (point a c p x y z).P = offset p+x*y*z := by
  rw [Oct.cubic]
  simp only [point,offset]
  ring

lemma read_place (x : Seed) : readPt (place x) = lift x := by
  simp [readPt,place,lift,Oct.map,point]

lemma place_inj : Function.Injective place := by
  intro i j he
  have h := congrArg readPt he
  rw [read_place,read_place] at h
  have hc (x : Seed) : (lift x).map Int.toNat = x := by simp only [lift,Oct.map,Int.toNat_natCast] <;> rfl
  exact (hc i).symm.trans ((congrArg (fun x => x.map Int.toNat) h).trans (hc j))

lemma read_inj : Function.Injective readPt := by
  rintro ⟨a,c,⟨v,d,g⟩,y,z,x⟩ ⟨a',c',⟨v',d',g'⟩,y',z',x'⟩ h
  simp only [readPt,point,Oct.mk.injEq] at h
  simp only [Prod.mk.injEq]
  omega

lemma active.place_mem (h : active M x) : place x ∈ grid M := by
  simp only [active,pair] at h
  simp only [place,grid,shifts,sym,segment,mem_product,mem_Icc,mem_erase]
  omega

def visible (I : Finset ℕ) (z : ℤ) := ∃ p ∈ I, (p:ℤ) = z
def atom (M W : ℕ) (I : Finset ℕ) (z : ℤ) : ℝ :=
  if visible I z ∧ z ∈ segment M then mass z.toNat/W else 0
def shade (V : Box) (M W : ℕ) (x : Oct ℤ) :=
  atom M W V.a x.a * atom M W V.b x.b * atom M W V.c x.c * atom M W V.d x.d *
  atom M W V.e x.e * atom M W V.f x.f * atom M W V.g x.g * atom M W V.h x.h

lemma atom_bound (h : Span M W) (I : Finset ℕ) (z : ℤ) : |atom M W I z| ≤ 1 := by
  unfold atom
  split_ifs with hz
  · have h0 := mem_Icc.mp hz.2
    have hp : 0 < (z.toNat:ℝ) := by exact_mod_cast (show 0 < z.toNat by omega)
    have ht := (Real.log_le_log hp (by exact_mod_cast (show z.toNat ≤ M by omega))).trans h.small_log
    rw [abs_of_nonneg (div_nonneg (mass_nonneg _) (by positivity))]
    exact div_le_one_of_le₀ ht (by positivity)
  · simp

lemma atom_at {p : ℕ} {I : Finset ℕ} (hp : p ∈ I) (hb : 1 ≤ p ∧ p ≤ M) :
    atom M W I p = mass p/W := by
  unfold atom
  have he : visible I p ∧ (p:ℤ) ∈ segment M :=
    ⟨⟨p,hp,rfl⟩,mem_Icc.mpr (by omega)⟩
  simp [he]

lemma active.value (h : active M x) (hx : x ∈ V.points) :
    shade V M W (lift x) = weight x / (W:ℝ)^8 := by
  obtain ⟨a,b,c,d,e,f,g,j⟩ := Oct.mem_points.mp hx
  obtain ⟨⟨ha,hc,_⟩,⟨hb,hf,_⟩,⟨hd,hh,_⟩,⟨he,hg,_⟩⟩ := h
  simp only [shade,lift,Oct.map,atom_at a ha,atom_at b hb,atom_at c hc,atom_at d hd,
    atom_at e he,atom_at f hf,atom_at g hg,atom_at j hh,weight,mass2,mass3,load,stem,twig]
  ring

lemma atom_some {I : Finset ℕ} {z : ℤ} (h : atom M W I z ≠ 0) : visible I z := by
  by_contra hn
  simp [atom,hn] at h

lemma shade_some {z : Oct ℤ} (h : shade V M W z ≠ 0) : ∃ x ∈ V.points, lift x = z := by
  simp only [shade,mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩ := h
  obtain ⟨a,ha,ea⟩ := atom_some ha
  obtain ⟨b,hb,eb⟩ := atom_some hb
  obtain ⟨c,hc,ec⟩ := atom_some hc
  obtain ⟨d,hd,ed⟩ := atom_some hd
  obtain ⟨e,he,ee⟩ := atom_some he
  obtain ⟨f,hf,ef⟩ := atom_some hf
  obtain ⟨g,hg,eg⟩ := atom_some hg
  obtain ⟨j,hj,ej⟩ := atom_some hh
  exact ⟨⟨a,b,c,d,e,f,g,j⟩,Oct.mem_points.mpr ⟨ha,hb,hc,hd,he,hf,hg,hj⟩,by
    simp only [lift,Oct.map,ea,eb,ec,ed,ee,ef,eg,ej]⟩

end EG05.Uniform
end
