import Mathlib
namespace ETP
noncomputable section
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Ind (n : ℕ) := Bool × Fin n × Fin n

variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}


def co (a : (Mat k n)ˣ) (i : Ind n) : k :=
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2

def pol (L : Subgroup (Mat k n)ˣ) {m : ℕ} (f : (Fin m → L) → k) :=
  ∃ p : MvPolynomial (Fin m × Ind n) k, ∀ x : Fin m → L,
    f x = MvPolynomial.eval (fun a => co (x a.1).val a.2) p

def reg (τ : Γ →* Equiv.Perm (Fin n)) {m : ℕ} (y : Fin m → Γ) (f : (Fin m → L) → k) :=
  pol L f ∧ ∀ (a : L) (x b : Fin m → L),
    (∀ i, (b i).val.val = a.val.val * (x i).val.val *
      Matrix.of (fun s r => a.val.inv (τ (y i)⁻¹ s) (τ (y i)⁻¹ r))) → f b = f x

def bi (δ : Γ →* MulAut L) {m : ℕ} (y : Fin m → Γ) (f : (Fin m → L) → k) :=
  pol L f ∧ ∀ (a b : L) (x : Fin m → L), f (fun i => a * x i * δ (y i) b) = f x

def small (n : ℕ) (W : Subgroup Γ) {m : ℕ} (y : Fin m → Γ) :=
  m ≤ n^2 + 2 ∧ ∀ i, y i ∈ W

def ok (n : ℕ) (W : Subgroup Γ) {m : ℕ} (y : Fin m → Γ) :=
  m ≤ 2*(n^2 + 3) ∧ ∀ i, y i ∈ W

def per (k : Type) [Field k] (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) : Mat k n :=
  Matrix.of fun i j => if i = τ g j then 1 else 0

def base {α : Type} {m : ℕ} (v : α) (y : Fin m → α) : Fin (m+1) → α :=
  Fin.cons (α := fun _ => α) v y

@[simp] theorem base_zero {α : Type} {m : ℕ} (a : α) (y : Fin m → α) : base a y 0 = a := rfl

@[simp] theorem base_succ {α : Type} {m : ℕ} (a : α) (y : Fin m → α) (i : Fin m) :
    base a y i.succ = y i := by simp [base]

def liftF (δ : Γ →* MulAut L) {m : ℕ} (y : Fin m → Γ) (f : (Fin m → L) → k)
    (x : Fin (m+1) → L) := f (fun i => x i.succ * δ (y i) (x 0)⁻¹)

def single (δ : Γ →* MulAut L) (S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d)
    {m : ℕ} (y : Fin m → Γ) (f : (Fin m → L) → k) :=
  S (m+1) (base 1 y) (liftF δ y f)

def trOp (τ : Γ →* Equiv.Perm (Fin n)) (δ : Γ →* MulAut L)
    (S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d) (g : Γ) :=
  single δ S (m := 1) (fun _ => g) (fun x => Matrix.trace ((x 0).val.val * per k τ g))

structure Rules (W : Subgroup Γ) (τ : Γ →* Equiv.Perm (Fin n)) (δ : Γ →* MulAut L)
    (S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d) : Prop where
  act : ∀ g (a : L) i j, (δ g a).val.val i j = a.val.val (τ g⁻¹ i) (τ g⁻¹ j)
  const : ∀ m y, ok n W y → ∀ c : k, S m y (fun _ => c) = c • (1 : Mat k d)
  plus : ∀ m y, ok n W y → ∀ f h, bi δ y f → bi δ y h → S m y (f+h) = S m y f + S m y h
  remap : ∀ m y, ok n W y → ∀ (r : ℕ) (s : Fin r → Fin m), ok n W (y ∘ s) →
    ∀ f, bi δ (y ∘ s) f → S m y (fun x => f (x ∘ s)) = S r (y ∘ s) f
  disj : ∀ m y, ok n W y → ∀ (r u : ℕ) (s : Fin r → Fin m) (q : Fin u → Fin m),
    Function.Injective s → Function.Injective q → (∀ i j, s i ≠ q j) →
    ∀ f h, bi δ (y ∘ s) f → bi δ (y ∘ q) h →
      S m y (fun x => f (x ∘ s) * h (x ∘ q)) = S r (y ∘ s) f * S u (y ∘ q) h
  tern : ∀ m y, ok n W y → ∀ (r : ℕ) (a b c : Fin r → Fin m),
    let z := fun i => y (a i) * (y (b i))⁻¹ * y (c i)
    ok n W z → ∀ f, bi δ z f →
      S m y (fun x => f (fun i => x (a i) * δ (y (a i) * (y (b i))⁻¹)
        ((x (b i))⁻¹ * x (c i)))) = S r z f

end
end ETP
