import Mathlib.Data.Nat.Prime.Defs

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/Prime.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.Prime -/
section

namespace OAI.NumberTheory.BSD.RADCOM

 
scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

end OAI.NumberTheory.BSD.RADCOM
