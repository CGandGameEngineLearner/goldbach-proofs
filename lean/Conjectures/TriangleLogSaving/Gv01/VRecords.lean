import Conjectures.TriangleLogSaving.Gv01.Piece0
import Conjectures.TriangleLogSaving.Gv01.Piece1
import Conjectures.TriangleLogSaving.Gv01.Piece2
import Conjectures.TriangleLogSaving.Gv01.Piece3
import Conjectures.TriangleLogSaving.Gv01.Piece4
import Conjectures.TriangleLogSaving.Gv01.Piece5
import Conjectures.TriangleLogSaving.Gv01.Piece6
import Conjectures.TriangleLogSaving.Gv01.Piece7
import Conjectures.TriangleLogSaving.Gv01.Piece8
import Conjectures.TriangleLogSaving.Gv01.Piece9
import Conjectures.TriangleLogSaving.Gv01.Piece10
import Conjectures.TriangleLogSaving.Gv01.Piece11
import Conjectures.TriangleLogSaving.Gv01.Piece12
import Conjectures.TriangleLogSaving.Gv01.Piece13
import Conjectures.TriangleLogSaving.Gv01.Piece14
import Conjectures.TriangleLogSaving.Gv01.Piece15

namespace GV01

def records : List Block := (List.append piece0
    (List.append piece1
    (List.append piece2
    (List.append piece3
    (List.append piece4
    (List.append piece5
    (List.append piece6
    (List.append piece7
    (List.append piece8
    (List.append piece9
    (List.append piece10
    (List.append piece11
    (List.append piece12
    (List.append piece13
    (List.append piece14
    (List.append piece15
    []))))))))))))))))
theorem record_ok : GoodBlocks records :=
  (append_good piece_ok0
    (append_good piece_ok1
    (append_good piece_ok2
    (append_good piece_ok3
    (append_good piece_ok4
    (append_good piece_ok5
    (append_good piece_ok6
    (append_good piece_ok7
    (append_good piece_ok8
    (append_good piece_ok9
    (append_good piece_ok10
    (append_good piece_ok11
    (append_good piece_ok12
    (append_good piece_ok13
    (append_good piece_ok14
    (append_good piece_ok15
    nil_good))))))))))))))))

end GV01
