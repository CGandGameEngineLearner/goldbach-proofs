import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerDefs

noncomputable section
namespace FTOD.EndWindow
open Finset Equiv Equiv.Perm Axis Patch
open scoped Classical

variable {l r : ℕ}

def inner (B : Finset (X l)) : Finset (Bonds l) :=
  univ.filter (fun e => e.1 ∈ B ∧ FSM.tip e ∈ B)

def Makes (I : Finset (Bonds l)) (n : ℕ) (σ : Perm (X l)) : Prop :=
  ∃ d : ℕ, d ≤ n ∧ ∃ p : Fin d → ↥I, FSM.net (fun i : I => tau l i.val) p = σ

variable {I : Finset (Bonds l)} {n m : ℕ} {x y z : X l} {σ ρ : Perm (X l)}

lemma Makes.one (I : Finset (Bonds l)) (n : ℕ) : Makes I n 1 :=
  ⟨0,Nat.zero_le _,Fin.elim0,rfl⟩

lemma Makes.inc (h : Makes I n σ) (hle : n ≤ m) : Makes I m σ := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd.trans hle,h⟩

lemma Makes.pre (i : I) (h : Makes I n σ) :
    Makes I (n+1) (tau l i.val * σ) := by
  obtain ⟨d,hd,p,rfl⟩ := h
  exact ⟨d+1,by omega,_,FSM.snoc _ p i⟩

lemma Makes.mul (h : Makes I n σ) (k : Makes I m ρ) : Makes I (n+m) (σ*ρ) := by
  obtain ⟨d,hd,p,rfl⟩ := h
  suffices hh : Makes I (d+m) (FSM.net (fun i : I => tau l i.val) p*ρ) from hh.inc (by omega)
  clear hd
  induction d with
  | zero => simpa [FSM.net] using k
  | succ d ih =>
    obtain ⟨⟨i,p⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (d+1) => ↥I)).surjective p
    rw [FSM.snoc,mul_assoc,Nat.succ_add]
    exact Makes.pre i (ih p)

lemma Makes.via (h : Makes I n (swap x y)) (k : Makes I m (swap y z)) :
    Makes I (m+n+m) (swap x z) := by
  by_cases hxy : x = y
  · subst x
    exact k.inc (by omega)
  by_cases hxz : x = z
  · subst x
    rw [swap_self]
    exact Makes.one _ _
  rw [swap_comm x z,← swap_mul_swap_mul_swap hxy hxz]
  exact (k.mul h).mul k

private def posAt (x : X l) (u : Fin 3 → ℕ) : X l := fun i => (u i : ZMod (l+3)) + x i

private lemma posAt_mem (x : X l) (u : Fin 3 → ℕ) (h : ∀ i, u i < r+3) :
    posAt x u ∈ slide (boxSites r l) x := by
  refine slide_box_mem.mpr ⟨fun i => u i,?_⟩
  ext i
  simp only [coord,Pi.add_apply,posAt,ZMod.val_natCast_of_lt (h i)]

private lemma path_one (x : X l) (u : Fin 3 → ℕ) (h : ∀ i, u i < r+3) :
    Makes (inner (slide (boxSites r l) x)) (2*∑ i, u i) (swap x (posAt x u)) := by
  generalize he : ∑ i, u i = n
  induction n generalizing u with
  | zero =>
    have hz (i : Fin 3) : u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he i (mem_univ _)
    have hu : posAt x u = x := by funext i; simp [posAt,hz]
    rw [hu,swap_self]
    exact Makes.one _ _
  | succ n ih =>
    obtain ⟨i,hi⟩ : ∃ i, 0 < u i := by
      by_contra! hh
      have hz (i) := Nat.eq_zero_of_le_zero (hh i)
      simp [hz] at he
    let v (j : Fin 3) := if j=i then u j-1 else u j
    have hv (j) : v j < r+3 := by unfold v; split <;> have := h j <;> omega
    have huv (j) : u j = v j + if i=j then 1 else 0 := by
      by_cases hij : i=j
      · subst j; simp [v]; omega
      · simp [v,hij,Ne.symm hij]
    have hs : ∑ j, v j = n := by
      have ht := sum_congr (s₁ := univ) rfl (fun j _ => huv j)
      rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),he] at ht
      omega
    let e : Bonds l := (posAt x v,i)
    have et : FSM.tip e = posAt x u := by
      funext j
      simp only [FSM.tip,e,posAt]
      rw [huv j]
      by_cases hij : i=j <;> simp [hij,Ne.symm]; ring
    have ei : e ∈ inner (slide (boxSites r l) x) :=
      mem_filter.mpr ⟨mem_univ _,posAt_mem _ _ hv,et.symm ▸ posAt_mem _ _ h⟩
    have step : Makes (inner (slide (boxSites r l) x)) 1 (swap (posAt x v) (posAt x u)) := by
      rw [← et]
      have aux := Makes.pre ⟨e,ei⟩ (Makes.one _ 0)
      rw [mul_one] at aux
      exact aux
    exact ((ih v hv hs).via step).inc (by omega)

def reach (r : ℕ) := 18*(r+3)

lemma path_between (x : X l) {y z : X l}
    (hy : y ∈ slide (boxSites r l) x) (hz : z ∈ slide (boxSites r l) x) :
    Makes (inner (slide (boxSites r l) x)) (reach r) (swap y z) := by
  have star (w : X l) (hw : w ∈ slide (boxSites r l) x) :
      Makes (inner (slide (boxSites r l) x)) (6*(r+3)) (swap x w) := by
    obtain ⟨u,rfl⟩ := slide_box_mem.mp hw
    have hv (i) := ZMod.val_lt (u i)
    apply (path_one x (fun i => (u i).val) hv).inc
    have hlo := sum_le_sum (s := univ) (fun i _ => (hv i).le)
    simp at hlo
    omega
  have hy' := star y hy
  rw [swap_comm] at hy'
  exact (hy'.via (star z hz)).inc (by unfold reach; omega)

end FTOD.EndWindow
