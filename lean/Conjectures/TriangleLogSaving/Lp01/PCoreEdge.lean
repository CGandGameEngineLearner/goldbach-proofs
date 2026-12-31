import Conjectures.TriangleLogSaving.Lp01.PBase
namespace LP01

def lowProd : ℕ := 0x6a597fcf51604643fc913ac328b80b83f146a5196356b1723184b1d1711a68f96e7ce57ca130a8157c9c46c7cb9e9b11698c4c2d01527df248aa2851a1f57210011be414ba5e71e31013669e7ee6769cbf322d05f8c406978a4cbd12ecff5d8f7719c636a2d3ee6ae9a157d005a4754fd54b340c595a4ccc6187d28a3e042658ed9a5144923e8aae5414ae3da818d2914b8963850f2e103d7d9d708c69297b103075f15108266bcb3abdf743a857c33f4c7043ab7e4cad869781915adf8bae607c46f365d421e4d615c238e51b18cce98aca54e684c5fbc81b2f0189cb17360faf4cb2e2d532576d7d3eb3afddf7daa31601fc7c0986b8a1c0b47db48c52a565e78d71a72d47dd64c504fc74fa35fc5082041044b25c241ab7d7c1adf283c67083f3251d483201845eeff1a8ca6aa0ecdd6b280b4e4fa5ed6857f77157bb3716ca312b1a31741c13f59d19f1a0379787ca6e7691a0d8bd8a7bbcb6123bff994fcc0d7d436d4d51b057662e46d3089df3509fd720a8c5a60d4557efe54d61d0943791d9877e5e2707b4bc99e4a4c3941b964f5c5ec3f7c6798185ce34652217f0f221e244454b3944aaad3bc25771f025f6568f767551b914b5ed00f350bf4c7c3de91528a756aa1260903c3ab1bec83a327b34d87400ff6a5239fc0fecbf7362532174120a515e088cf098773f0758fee87ca573e1bf2b6e18a67b1c7bea123b43d96fe0ce52bc0eeb933a3b40b200dc76e3fb068b2ede004d303050f31dd2dee0edbe11779bd89bfc1998c317434f8c4e6c1dd461f2db114614325c683ecc6354d5f0af53e53a1ce184ff989c6d16182e283f9a1dca239df65bec950f5afb15ed145b19835adac4cdad436e2cdfec50d93350bdee238579ed8d2c5d02725fd81194826b00da5bfa5895741a15d24ee5109f17ebb2612be8b123312073e8078bbacb210e45b68cea447ccbce29129b47e97c3db081d8be7e169c7c2907195312e2f4cd505c424347c8069c09f8af2e4214af2bce487fb8fdcb5782e5350e203706a1e87be657b97ff22d101a20bed68761b62f781312c97ec5b44e8a2cd0422a65bb390d2f
def rowProd (x : ℕ) : ℕ := Nat.mul x (Nat.sub 82990547640 x)
def testProd (j : ℕ) : ℕ :=
  let x := Nat.add 20747636911 (Nat.mul 2 j)
  Nat.mul (Nat.mul (rowProd x) (rowProd (Nat.add x 6973568802)))
    (rowProd (Nat.add x 13947137604))
def okLow (j : ℕ) : Bool := Nat.beq (Nat.gcd (testProd j) lowProd) 1

def Sole (h x y : ℕ) : Prop :=
  ∀ j ∈ A, (j+h) % k ∈ A → j = x ∧ (j+h) % k = y

def Only (d y : ℕ) : Prop :=
  ∀ j ∈ A, ∀ z ∈ col j, d ∣ z → j = y

def edgeProbes : List (ℕ × ℕ) := [
  (86675647,71664),
  (86725837,82929),
  (86704617,164679),
  (87033677,375044),
  (87254297,575834),
  (87276307,633399),
  (87303527,375044),
  (87320777,375044),
  (87334952,375044),
  (87638057,375044),
  (87792212,1113749),
  (87813007,1170099)]

def pairLow (r : ℕ) : Bool :=
  let y := Nat.add 4 (Nat.mul 5 r)
  (!okLow y) || edgeProbes.all (fun t =>
    let x := Nat.sub (Nat.add y 3486784401) t.1
    Nat.blt 3400249652 x || (!okLow x) || Nat.beq y t.2)

def fixedLow (d y r : ℕ) : Bool :=
  let z := Nat.mul d r
  let j := Nat.mod (Nat.div (Nat.sub z 20747636911) 2) 3486784401
  Nat.beq (Nat.mod z 2) 0 || (!okLow j) || Nat.beq j y || Nat.beq j 1150944923

def eRun (f : ℕ → Bool) (a n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun r ih => f (Nat.add a r) && ih) n

def Checked (f : ℕ → Bool) (a n : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < a+n → f i = true

theorem Checked.join {f : ℕ → Bool} {a n m : ℕ} (u : Checked f a n)
    (v : Checked f (a+n) m) : Checked f a (n+m) := by
  intro i h₁ h₂
  by_cases e : i < a+n
  · exact u i h₁ e
  · exact v i (by omega) (by omega)

theorem Checked.run (f : ℕ → Bool) (a n : ℕ)
    (h : eRun f a n = true) : Checked f a n := by
  induction n with
  | zero => intro i h₁ h₂; omega
  | succ n ih =>
    change (f (a+n) && eRun f a n) = true at h
    intro i h₁ h₂
    by_cases he : i = a+n
    · exact he.symm ▸ (Bool.and_eq_true_iff.mp h).1
    exact ih (Bool.and_eq_true_iff.mp h).2 i h₁ (by omega)
end LP01
