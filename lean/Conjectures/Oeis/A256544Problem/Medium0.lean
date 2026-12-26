import Conjectures.Oeis.A256544Problem.ShelfR00
import Conjectures.Oeis.A256544Problem.ShelfR01
import Conjectures.Oeis.A256544Problem.ShelfR02
import Conjectures.Oeis.A256544Problem.ShelfR03
import Conjectures.Oeis.A256544Problem.ShelfR04
import Conjectures.Oeis.A256544Problem.ShelfR05
import Conjectures.Oeis.A256544Problem.ShelfR06
import Conjectures.Oeis.A256544Problem.ShelfR07
import Conjectures.Oeis.A256544Problem.ShelfR08
import Conjectures.Oeis.A256544Problem.ShelfR09
import Conjectures.Oeis.A256544Problem.ShelfR10
import Conjectures.Oeis.A256544Problem.ShelfR11
import Conjectures.Oeis.A256544Problem.ShelfR12
import Conjectures.Oeis.A256544Problem.ShelfR13
import Conjectures.Oeis.A256544Problem.ShelfR14
import Conjectures.Oeis.A256544Problem.ShelfR15
import Conjectures.Oeis.A256544Problem.ShelfR16
import Conjectures.Oeis.A256544Problem.ShelfR17
import Conjectures.Oeis.A256544Problem.ShelfR18
import Conjectures.Oeis.A256544Problem.ShelfR19
import Conjectures.Oeis.A256544Problem.ShelfR20
import Conjectures.Oeis.A256544Problem.ShelfR21
import Conjectures.Oeis.A256544Problem.ShelfR22
import Conjectures.Oeis.A256544Problem.ShelfR23
import Conjectures.Oeis.A256544Problem.ShelfR24
import Conjectures.Oeis.A256544Problem.ShelfR25
import Conjectures.Oeis.A256544Problem.ShelfR26
import Conjectures.Oeis.A256544Problem.ShelfR27
import Conjectures.Oeis.A256544Problem.ShelfR28
import Conjectures.Oeis.A256544Problem.ShelfR29

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Local
theorem medium0 : Books 120 490 :=
  (Books.join (Books.join (Books.join shelfR00 shelfR01) (Books.join shelfR02 (Books.join shelfR03 shelfR04))) (Books.join (Books.join shelfR05 shelfR06) (Books.join shelfR07 (Books.join shelfR08 shelfR09))))
end Triad.Local

namespace Triad.Local
theorem medium1 : Books 490 755 :=
  (Books.join (Books.join (Books.join shelfR10 shelfR11) (Books.join shelfR12 (Books.join shelfR13 shelfR14))) (Books.join (Books.join shelfR15 shelfR16) (Books.join shelfR17 (Books.join shelfR18 shelfR19))))
end Triad.Local

namespace Triad.Local
theorem medium2 : Books 755 938 :=
  (Books.join (Books.join (Books.join shelfR20 shelfR21) (Books.join shelfR22 (Books.join shelfR23 shelfR24))) (Books.join (Books.join shelfR25 shelfR26) (Books.join shelfR27 (Books.join shelfR28 shelfR29))))
end Triad.Local

end A256544ProblemProof
