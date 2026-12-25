import Conjectures.TriangleLogSaving.Oa02.Plane
open Finset
namespace WOa02

def det (p q : Pt) := p.1*q.2 - p.2*q.1
def diag (p : Pt) := p.1 = p.2
def allow (f : Bool) (p : Pt) : Prop := f = true → det p R ≠ 0 ∧ det p T ≠ 0
instance (p : Pt) : Decidable (diag p) := by unfold diag; infer_instance
instance (f : Bool) (p : Pt) : Decidable (allow f p) := by unfold allow; infer_instance

def okPair (p q : Pt) : Prop := det p q = 0 → p = 0 ∨ q = 0 ∨ (diag p ∧ diag q)
instance (p q : Pt) : Decidable (okPair p q) := by unfold okPair; infer_instance

def pairs (A B : Finset Sub) := ∀ p ∈ A.image pr, ∀ q ∈ B.image pr, okPair p q
instance (A B : Finset Sub) : Decidable (pairs A B) := by unfold pairs; infer_instance

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 32768 in
lemma checked : pairs S1F S2F ∧ pairs S1F S3F ∧ pairs S2F S3F := by decide +kernel

def zg (S : Finset Sub) := S.filter (fun U => pr U = 0)
def dg (S : Finset Sub) := S.filter (fun U => diag (pr U))
def og (f : Bool) (S : Finset Sub) := S.filter (fun U => ¬ diag (pr U) ∧ allow f (pr U))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 32768 in
lemma sizes : (dg S1F).card = 20 ∧ (dg S2F).card = 9 ∧ (dg S3F).card = 44 ∧
    (zg S1F).card = 4 ∧ (zg S2F).card = 1 ∧ (zg S3F).card = 4 ∧
    (og false S1F).card = 39 ∧ (og false S2F).card = 52 ∧ (og false S3F).card = 80 ∧
    (og true S1F).card = 32 ∧ (og true S2F).card = 52 ∧ (og true S3F).card = 80 := by decide +kernel

lemma okAt {A B : Finset Sub} (h : pairs A B) {U V : Sub} (hu : U ∈ A) (hv : V ∈ B) :
    okPair (pr U) (pr V) := h _ (mem_image_of_mem pr hu) _ (mem_image_of_mem pr hv)

def possible (f : Bool) (p q r : Pt) : Prop := ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
  (f = true → act R a b ≠ 0 ∧ act T a b ≠ 0) ∧ act p a b = 0 ∧ act q a b = 0 ∧ act r a b = 0

def off (f : Bool) (p : Pt) := ¬ diag p ∧ allow f p

def cases4 (f : Bool) (p q r : Pt) : Prop := (diag p ∧ diag q ∧ diag r) ∨
  (off f p ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ off f q ∧ r = 0) ∨ (p = 0 ∧ q = 0 ∧ off f r)

lemma vanish (p q : Pt) (a b : ℝ) (hp : act p a b = 0) :
    (det p q : ℝ)*a = -(p.2 : ℝ)*act q a b ∧ (det p q : ℝ)*b = (p.1 : ℝ)*act q a b := by
  unfold act at *; unfold det; push_cast
  constructor
  · linear_combination (q.2 : ℝ)*hp
  · linear_combination -(q.1 : ℝ)*hp

lemma dz {p q : Pt} {a b : ℝ} (hn : a ≠ 0 ∨ b ≠ 0) (hp : act p a b = 0) (hq : act q a b = 0) : det p q = 0 := by
  obtain ⟨u,v⟩ := vanish p q a b hp
  rw [hq,mul_zero] at u v
  have h : (det p q : ℝ) = 0 := hn.elim (fun h => (mul_eq_zero.mp u).resolve_right h) (fun h => (mul_eq_zero.mp v).resolve_right h)
  exact_mod_cast h
lemma notDiag {p : Pt} (h : ¬ diag p) : p ≠ 0 := by rintro rfl; exact h rfl
lemma dn {p q : Pt} {a b : ℝ} (h : ¬ diag p) (hp : act p a b = 0) (hq : act q a b ≠ 0) : det p q ≠ 0 := by
  intro hz; obtain ⟨u,v⟩ := vanish p q a b hp
  rw [hz,Int.cast_zero,zero_mul] at u v
  have h1 := (mul_eq_zero.mp v.symm).resolve_right hq
  have h2 := neg_eq_zero.mp ((mul_eq_zero.mp u.symm).resolve_right hq)
  exact h (show p.1 = p.2 by exact_mod_cast h1.trans h2.symm)

lemma offVec {f : Bool} {p : Pt} (h : off f p) : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (f = true → act R a b ≠ 0 ∧ act T a b ≠ 0) ∧ act p a b = 0 := by
  refine ⟨(p.2 : ℝ),-(p.1 : ℝ),?_,?_,by unfold act; ring⟩
  · by_cases hz : p.2 = 0
    · right; apply neg_ne_zero.mpr; exact_mod_cast (show p.1 ≠ 0 from fun he => h.1 (he.trans hz.symm))
    · left; exact_mod_cast hz
  · intro hf
    have aux (q : Pt) (he : det p q ≠ 0) : act q p.2 (-p.1) ≠ 0 := by
      have eq : act q p.2 (-p.1) = -(det p q : ℝ) := by unfold act det; push_cast; ring
      rw [eq]; apply neg_ne_zero.mpr; exact_mod_cast he
    exact ⟨aux _ (h.2 hf).1,aux _ (h.2 hf).2⟩

lemma classify (f : Bool) (p q r : Pt) (pq : okPair p q) (ps : okPair p r) (qs : okPair q r) :
    possible f p q r ↔ cases4 f p q r := by
  constructor
  · rintro ⟨a,b,hn,hf,hp,hq,hr⟩
    have aux (u : Pt) (hu : act u a b = 0) (h : ¬ diag u) : off f u :=
      ⟨h,fun g => ⟨dn h hu (hf g).1,dn h hu (hf g).2⟩⟩
    have l := pq (dz hn hp hq); have m := ps (dz hn hp hr); have n := qs (dz hn hq hr)
    have fst {u v : Pt} (h : u = 0 ∨ v = 0 ∨ diag u ∧ diag v) (hu : ¬ diag u) : v = 0 :=
      ((h.resolve_left (notDiag hu)).resolve_right (fun z => hu z.1))
    have snd {u v : Pt} (h : u = 0 ∨ v = 0 ∨ diag u ∧ diag v) (hv : ¬ diag v) : u = 0 :=
      h.resolve_right (fun g => g.elim (notDiag hv) (fun z => hv z.2))
    by_cases u : diag p
    · by_cases v : diag q
      · by_cases w : diag r
        · exact .inl ⟨u,v,w⟩
        · exact .inr (.inr (.inr ⟨snd m w,snd n w,aux _ hr w⟩))
      · exact .inr (.inr (.inl ⟨snd l v,aux _ hq v,fst n v⟩))
    · exact .inr (.inl ⟨aux _ hp u,fst l u,fst m u⟩)
  · have z (a b : ℝ) : act 0 a b = 0 := by simp [act]
    rintro (⟨u,v,w⟩ | ⟨h,rfl,rfl⟩ | ⟨rfl,h,rfl⟩ | ⟨rfl,rfl,h⟩)
    · have di {x : Pt} (hx : diag x) : act x 1 (-1) = 0 := by unfold diag at hx; unfold act; rw [hx]; ring
      exact ⟨1,-1,.inl one_ne_zero,fun _ => by norm_num [act,R,T],di u,di v,di w⟩
    · obtain ⟨a,b,hn,hf,he⟩ := offVec h; exact ⟨a,b,hn,hf,he,z a b,z a b⟩
    · obtain ⟨a,b,hn,hf,he⟩ := offVec h; exact ⟨a,b,hn,hf,z a b,he,z a b⟩
    · obtain ⟨a,b,hn,hf,he⟩ := offVec h; exact ⟨a,b,hn,hf,z a b,z a b,he⟩
end WOa02
