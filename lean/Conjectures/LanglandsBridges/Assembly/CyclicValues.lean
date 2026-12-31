import Conjectures.LanglandsBridges.Assembly.FlagGeometry
namespace V1Assembly.TraceRoute
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
set_option maxHeartbeats 1500000

theorem cyclicValues (τ : Representation ℂ G V) (ℓ : V →ₗ[ℂ] ℂ) (q : G →* H)
    (χ : G →* ℂˣ) (W : V → H → ℂ) (v : V)
    (span : Submodule.span ℂ (Set.range (fun g => τ g v)) = ⊤)
    (sur : Function.Surjective q) (ev : ∀ w, ℓ w = W w 1)
    (act : ∀ p w a, W (τ p w) a = (χ p : ℂ) * W w (a * q p))
    (lin : ∀ (c : ℂ) w t, W (c • w) t = c * W w t) :
    ∀ w, W w ∈ orbit (W v) := by
  have formula (g : G) (w : V) : ℓ (τ g w) = (χ g : ℂ) * W w (q g) := by
    rw [ev,act,one_mul]
  have add (x y : V) : W (x+y) = W x + W y := by
    funext a
    obtain ⟨g,rfl⟩ := sur a
    apply mul_left_cancel₀ (χ g).ne_zero
    rw [Pi.add_apply,mul_add,← formula,← formula,← formula,map_add,map_add]
  intro w
  have hw : w ∈ Submodule.span ℂ (Set.range (fun g => τ g v)) := by rw [span];trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    have eq : W (τ g v) = (χ g : ℂ) • (fun x => W v (x * q g)) := funext (act g v)
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q g,rfl⟩)
  | zero =>
    have hz : W 0 = 0 := by funext t;simpa using lin 0 v t
    rw [hz]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show W (c • x) = c • W x from funext (lin c x)]
    exact Submodule.smul_mem _ _ hx

theorem cyclicLeft {f y : H → ℂ} (hy : y ∈ orbit f) {g : H} (inv : ∀ a, f (g*a) = f a) :
    ∀ a, y (g*a) = y a := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b,rfl⟩ := hz
    intro a
    exact (congrArg f (mul_assoc g a b)).trans (inv _)
  | zero => simp
  | add x y _ _ hx hy => intro a; simp only [Pi.add_apply,hx,hy]
  | smul c x _ hx => intro a; simp only [Pi.smul_apply,hx]
#print axioms cyclicValues
#print axioms cyclicLeft
end V1Assembly.TraceRoute
