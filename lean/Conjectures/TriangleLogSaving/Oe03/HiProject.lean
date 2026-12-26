import Conjectures.TriangleLogSaving.Oe03.HiMove

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


/- For each of eight possible translations, the bits in a mask index
the 192 combinations of a pair of anchors, a preferred label, and
a translation. Nonzero intersection is needed. The final mask in every
group imposes no condition on the weight of the translation. -/

def chunk (j : ℕ) : ℕ := (0x6666666969696666665a5a5a5555553c3c3c3333330f0f0f67666e7d6b6976666e5e7a7a55777dbe7c3cb3773b8f1f2fe66666e96969e66666da5a5ad555553c3c7c3333730f0f4f667ee66969e9666fe65a5bda555dd53c3dbc333bb30f6f8f66e66669e96966e6665ada5a55d5553c3c3c3333330f0f0f6e66766b696d6e66675a5a5f5f55553d3c3d3733375f0f0f766766697d6b6776665b5e5a5555573cbe3e3bb3332f8f0f6666676969796666767a5a5a7555557c3c3c7333330f0f1f999999969696999999a5a5a5aaaaaa3c3c3c3333330f0f0f9b999dbe9796b9999dadb5b5aabbbe7dbc3c73bb374f2f1fd99999d69696d99999e5a5a5eaaaaa3c3cbc3333b30f0f8f99bdd99696d6999fd9a5a7e5aaaeea3c3e7c3337730f9f4f99d99996d69699d999a5e5a5aaeaaa3c3c3c3333330f0f0f9d99b997969e9d999ba5a5afafaaaa3e3c3e3b333baf0f0fb99b9996be979bb999a7ada5aaaaab3c7d3d3773331f4f0f99999b9696b69999b9b5a5a5baaaaabc3c3cb333330f0f2f9999999696969999995a5a5a555555c3c3c3cccccc0f0f0f9d999bd79e96d9999b5bdada55ddd7ebd3c3ecddce2f4f8fb99999b69696b999997a5a5a755555c3c3d3ccccdc0f0f1f99dbb99696b6999fb95a5e7a555775c3c7e3ccceec0f9f2f99b99996b69699b9995a7a5a557555c3c3c3cccccc0f0f0f9b99d99e96979b999d5a5a5f5f5555c7c3c7cdcccd5f0f0fd99d9996d79e9dd9995e5b5a55555dc3ebcbceeccc8f2f0f99999d9696d69999d9da5a5ad55555d3c3c3dccccc0f0f4f666666696969666666a5a5a5aaaaaac3c3c3cccccc0f0f0f6e6667eb6d69e66667a7e5e5aaeeebd7e3c3dceecd1f8f4f766666796969766666b5a5a5baaaaac3c3e3ccccec0f0f2f66e776696979666f76a5adb5aaabbac3cbd3cccddc0f6f1f667666697969667666a5b5a5aabaaac3c3c3cccccc0f0f0f6766e66d696b67666ea5a5afafaaaacbc3cbceccceaf0f0fe66e6669eb6d6ee666ada7a5aaaaaec3d7c7cddccc4f1f0f66666e6969e96666e6e5a5a5eaaaaae3c3c3eccccc0f0f8f666666969696666666a5a5a5555555c3c3c3333333f0f0f07666e6d7b6966766e6e5a7a75577d7ebc7c33b77b3f8f1f26e66669e96966e6666ada5a55d5555c3c3c7333337f0f0f466e76e96969e66f66ea5b5ad55d55dc3d3cb33b33bf0f6f8666e66969e96666e66a5ada5555d55c3c3c3333333f0f0f0e66667b696d6e66676a5a5f5f55555d3c3d3733373f5f0f067766696d7b6766766b5e5a5555575c3ebe3b33b33f2f8f0666676969697666667a7a5a5575555c7c3c3373333f0f0f19999996969699999995a5a5aaaaaaac3c3c3333333f0f0f0b999d9eb79699b99d9da5b5baabbebd7cbc337bb73f4f2f19d99996d69699d99995e5a5aaeaaaac3c3cb33333bf0f0f899db9d69696d99f99d5a7a5eaaeaaec3e3c7337337f0f9f4999d99696d69999d995a5e5aaaaeaac3c3c3333333f0f0f0d9999b7969e9d999b95a5afafaaaaae3c3e3b333b3faf0f09bb99969eb79b99b997ada5aaaaabac3d7d3733733f1f4f09999b969696b99999b5b5a5aabaaaacbc3c33b3333f0f0f2999999696969999999a5a5a55555553c3c3cccccccf0f0f0d999b97de9699d99b9b5adad55dd7dbe3d3cceddecf2f4f89b99996b69699b9999a7a5a55755553c3c3dcccccdf0f0f199bd9b69696b99f99ba5e5a75575573c7c3ecceccef0f9f2999b99696b69999b99a5a7a55557553c3c3cccccccf0f0f0b9999de96979b999d9a5a5f5f555557c3c7cdcccdcf5f0f09dd999697de9d99d99e5b5a55555d53cbebcecceccf8f2f09999d969696d99999dada5a55d55553d3c3ccdccccf0f0f46666669696966666665a5a5aaaaaaa3c3c3cccccccf0f0f0e66676bed6966e66767a5e5eaaeebe7d3e3ccdeedcf1f8f46766669796966766665b5a5aabaaaa3c3c3ecccccef0f0f2667e6796969766f6675ada5baabaab3cbc3dccdccdf0f6f16667669697966667665a5b5aaaabaa3c3c3cccccccf0f0f076666ed696b67666e65a5afafaaaaabc3cbcecccecfaf0f06ee66696bed6e66e66da7a5aaaaaea3c7d7cdccdccf4f1f06666e696969e66666e5e5a5aaeaaaa3e3c3cceccccf0f0f8 >>> (1536*j)) % 2^1536

def layer (j v : ℕ) : ℕ := (chunk j >>> (192*v)) % 2^192

def scale (n : ℕ) : ℕ := if n < 78 then 7 else min 7 ((n-78)/2)

def band (j n : ℕ) := layer j (scale n)

def bands (f : ℕ → ℕ) : ℕ :=
  band 0 (f 0) &&& band 1 (f 1) &&& band 2 (f 2) &&& band 3 (f 3) &&&
  band 4 (f 4) &&& band 5 (f 5) &&& band 6 (f 6) &&& band 7 (f 7)

def active (z : ℕ) : Bool := bands (fun j => pop (z ^^^ c j)) != 0

def usable (p : Atom × Atom) (t : ℕ) : Bool :=
  (t != 0) && close p.1 p.2 && pref p.1 p.2 t

def demand (p : Atom × Atom) (t q j : ℕ) : ℕ :=
  let d := c q ^^^ c j
  if d = 0 then w t
  else if d = p.1.z then w (p.1.t ^^^ t)
  else if d = p.2.z then w (p.2.t ^^^ t)
  else if d = (p.1.z ^^^ p.2.z) then w ((p.1.t ^^^ p.2.t) ^^^ t)
  else 0

lemma layer_subset : ∀ j ∈ range 8, ∀ v ∈ range 8,
    layer j 7 &&& layer j v = layer j 7 := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
lemma existence : ∀ p ∈ bases, ∀ t ∈ L, usable p t = true →
    ∀ q ∈ range 8, bands (demand p t q) ≠ 0 := by decide +kernel

end O3.Hi
