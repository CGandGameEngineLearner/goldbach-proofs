import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.ChevalleySigns
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace LanglandsGroups.ChevalleyAllTypes.SignDomain
variable {M : Type*} [AddCommGroup M] {D : SignDomain M}

def gauge (s : M → ℤ) (N : M → M → ℤ) (x y : M) :=
  s x * s y * s (x+y) * N x y

theorem laws_gauge {N : M → M → ℤ} (L : D.Laws N)
    (s : M → ℤ) (sq : ∀ x, s x * s x = 1) (ev : ∀ x, s (-x) = s x) :
    D.Laws (gauge s N) where
  support x y := by
    have nz (a : M) : s a ≠ 0 := fun h => by simpa [h] using sq a
    simp [gauge,nz,L.support]
  skew x y := by unfold gauge; rw [add_comm x y,L.skew]; ring
  neg x y := by unfold gauge; rw [L.neg, ← neg_add, ev, ev, ev]; ring
  cyclic x y h := by
    unfold gauge
    rw [ev,← sub_eq_add_neg,add_sub_cancel]
    linear_combination (s x * s y * s (x-y)) * L.cyclic x y h
  quad x y a b h e := by
    have eq := e.2.1
    have left : a+(b-x) = y := by rw [← add_sub_assoc,eq,add_sub_cancel_left]
    have right : b+(a-x) = y := by rw [← add_sub_assoc,add_comm b a,eq,add_sub_cancel_left]
    unfold gauge
    rw [eq,ev,← sub_eq_add_neg,← sub_eq_add_neg,← sub_eq_add_neg, add_sub_cancel_left,left,right]
    let C := s a * s b * s x * s y
    calc
      _ = C * ((s (x+y) * s (x+y)) * (N a b * N (x+y) (-x))) := by unfold C; ring
      _ = C * ((s (b-x) * s (b-x)) * (N b (-x) * N a (b-x)) -
          (s (a-x) * s (a-x)) * (N a (-x) * N b (a-x))) := by rw [sq,sq,sq,L.quad x y a b h e]; ring
      _ = _ := by unfold C; ring

/-- With a separating additive weight the extraspecial decomposition is unique. -/
theorem extra_unique (inj : Set.InjOn D.w {x | D.root x})
    {x y a b : M} (h : D.extra x y) (k : D.extra a b) (e : x+y = a+b) : x = a ∧ y = b := by
  obtain ⟨hxy,hx,hy,le,no⟩ := h
  obtain ⟨hab,ha,hb,le',no'⟩ := k
  have wt : D.w x = D.w a := by
    rcases lt_trichotomy (D.w x) (D.w a) with l|l|l
    · exact (no' ⟨x,y,hxy,e,hx,hy,l,l.trans_le le'⟩).elim
    · exact l
    · exact (no ⟨a,b,hab,e.symm,ha,hb,l,l.trans_le le⟩).elim
  have eq := inj hxy.1 hab.1 wt
  subst a
  exact ⟨rfl,add_left_cancel e⟩

/-- Independent prescribed flips on the extraspecial pairs, relative to
one solution. The induction works one weight layer at a time. -/
theorem choose_signs (inj : Set.InjOn D.w {x | D.root x})
    (f : M → M → ℤ) (hf : ∀ x y, D.extra x y → f x y * f x y = 1)
    (n : ℕ) : ∃ s : M → ℤ, (∀ x, s x * s x = 1) ∧
      ∀ x y, D.extra x y → D.w (x+y) ≤ n → s x * s y * s (x+y) = f x y := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun _ => by simp, ?_⟩
    intro x y h e
    rw [map_add] at e
    have := h.2.1
    have := h.2.2.1
    omega
  | succ n ih =>
    obtain ⟨s,sq,hs⟩ := ih
    have step (z : M) : ∃ v : ℤ, v*v = 1 ∧ (D.w z ≤ n → v = s z) ∧
        ∀ x y, D.extra x y → x+y = z → s x * s y * v = f x y := by
      by_cases h : D.w z ≤ n
      · exact ⟨s z,sq z,fun _ => rfl,fun x y e p => by rw [← p]; exact hs x y e (p ▸ h)⟩
      by_cases k : ∃ x y, D.extra x y ∧ x+y = z
      swap
      · exact ⟨1,by decide,fun he => (h he).elim,fun x y e p => (k ⟨x,y,e,p⟩).elim⟩
      obtain ⟨a,b,e,rfl⟩ := k
      refine ⟨s a * s b * f a b,?_, fun he => (h he).elim,?_⟩
      · rw [mul_mul_mul_comm, mul_mul_mul_comm (s a),sq,sq,hf a b e]; norm_num
      · intro x y ex p
        obtain ⟨rfl,rfl⟩ := extra_unique inj ex e p
        rw [← mul_assoc,mul_mul_mul_comm,sq,sq,one_mul,one_mul]
    choose g hg using step
    refine ⟨g,fun z => (hg z).1,?_⟩
    intro x y h e
    have := h.2.1
    have := h.2.2.1
    rw [map_add] at e
    rw [(hg x).2.1 (by omega),(hg y).2.1 (by omega)]
    exact (hg (x+y)).2.2 x y h rfl

theorem prescribe {N : M → M → ℤ} (L : D.Laws N)
    (inj : Set.InjOn D.w {x | D.root x}) (n : ℕ) (bound : ∀ x, D.root x → D.w x ≤ n)
    (f : M → M → ℤ) (hf : ∀ x y, D.extra x y → f x y * f x y = 1) :
    ∃ T, D.Laws T ∧ (∀ x y, D.extra x y → T x y = f x y * N x y) ∧
      ∀ x y, T x y * T x y = N x y * N x y := by
  obtain ⟨s,sq,hs⟩ := choose_signs inj f hf n
  let t (x : M) := if D.w x = 0 then 1 else if 0 < D.w x then s x else s (-x)
  have ht (x : M) : t x * t x = 1 := by unfold t; split_ifs <;> simp [sq]
  have ev (x : M) : t (-x) = t x := by
    simp only [t,map_neg,neg_neg]
    split_ifs <;> first | rfl | omega
  refine ⟨gauge t N,laws_gauge L t ht ev,?_,?_⟩
  · intro x y e
    have aux (z : M) (h : 0 < D.w z) : t z = s z := by simp [t,h,h.ne']
    have hx := e.2.1
    have hy := e.2.2.1
    rw [gauge,aux x hx,aux y hy,aux (x+y) (by rw [map_add]; omega),
      hs x y e (bound _ e.1.2.2)]
  · intro x y
    unfold gauge
    rw [mul_mul_mul_comm, mul_mul_mul_comm (t x * t y), mul_mul_mul_comm (t x),
      ht,ht,ht,one_mul,one_mul,one_mul]

end LanglandsGroups.ChevalleyAllTypes.SignDomain
