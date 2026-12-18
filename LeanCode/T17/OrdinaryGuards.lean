import T17.LabelsActive
import T17.OrdinaryRow00

/-! The sorted Gram boxes do not depend on the witness.
The first row's negative determinant polynomials serve all eleven. -/
namespace T17.Anchors.PlainProof
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

namespace W000000
theorem guard : guardPass 0 0 0 box aux = true := by decide +kernel
end W000000

namespace W000100
theorem guard : guardPass 1 0 0 box aux = true := by decide +kernel
end W000100

namespace W000200
theorem guard : guardPass 2 0 0 box aux = true := by decide +kernel
end W000200

namespace W000300
theorem guard : guardPass 3 0 0 box aux = true := by decide +kernel
end W000300

namespace W000400
theorem guard : guardPass 4 0 0 box aux = true := by decide +kernel
end W000400

namespace W000500
theorem guard : guardPass 5 0 0 box aux = true := by decide +kernel
end W000500

namespace W000110
theorem guard : guardPass 1 1 0 box aux = true := by decide +kernel
end W000110

namespace W000210
theorem guard : guardPass 2 1 0 box aux = true := by decide +kernel
end W000210

namespace W000310
theorem guard : guardPass 3 1 0 box aux = true := by decide +kernel
end W000310

namespace W000410
theorem guard : guardPass 4 1 0 box aux = true := by decide +kernel
end W000410

namespace W000510
theorem guard : guardPass 5 1 0 box aux = true := by decide +kernel
end W000510

namespace W000220
theorem guard : guardPass 2 2 0 box aux = true := by decide +kernel
end W000220

namespace W000320
theorem guard : guardPass 3 2 0 box aux = true := by decide +kernel
end W000320

namespace W000420
theorem guard : guardPass 4 2 0 box aux = true := by decide +kernel
end W000420

namespace W000520
theorem guard : guardPass 5 2 0 box aux = true := by decide +kernel
end W000520

namespace W000330
theorem guard : guardPass 3 3 0 box aux = true := by decide +kernel
end W000330

namespace W000430
theorem guard : guardPass 4 3 0 box aux = true := by decide +kernel
end W000430

namespace W000530
theorem guard : guardPass 5 3 0 box aux = true := by decide +kernel
end W000530

namespace W000440
theorem guard : guardPass 4 4 0 box aux = true := by decide +kernel
end W000440

namespace W000540
theorem guard : guardPass 5 4 0 box aux = true := by decide +kernel
end W000540

namespace W000550
theorem guard : guardPass 5 5 0 box aux = true := by decide +kernel
end W000550

namespace W000111
theorem guard : guardPass 1 1 1 box aux = true := by decide +kernel
end W000111

namespace W000211
theorem guard : guardPass 2 1 1 box aux = true := by decide +kernel
end W000211

namespace W000311
theorem guard : guardPass 3 1 1 box aux = true := by decide +kernel
end W000311

namespace W000411
theorem guard : guardPass 4 1 1 box aux = true := by decide +kernel
end W000411

namespace W000511
theorem guard : guardPass 5 1 1 box aux = true := by decide +kernel
end W000511

namespace W000221
theorem guard : guardPass 2 2 1 box aux = true := by decide +kernel
end W000221

namespace W000321
theorem guard : guardPass 3 2 1 box aux = true := by decide +kernel
end W000321

namespace W000421
theorem guard : guardPass 4 2 1 box aux = true := by decide +kernel
end W000421

namespace W000521
theorem guard : guardPass 5 2 1 box aux = true := by decide +kernel
end W000521

namespace W000331
theorem guard : guardPass 3 3 1 box aux = true := by decide +kernel
end W000331

namespace W000431
theorem guard : guardPass 4 3 1 box aux = true := by decide +kernel
end W000431

namespace W000531
theorem guard : guardPass 5 3 1 box aux = true := by decide +kernel
end W000531

namespace W000441
theorem guard : guardPass 4 4 1 box aux = true := by decide +kernel
end W000441

namespace W000541
theorem guard : guardPass 5 4 1 box aux = true := by decide +kernel
end W000541

namespace W000551
theorem guard : guardPass 5 5 1 box aux = true := by decide +kernel
end W000551

namespace W000222
theorem guard : guardPass 2 2 2 box aux = true := by decide +kernel
end W000222

namespace W000322
theorem guard : guardPass 3 2 2 box aux = true := by decide +kernel
end W000322

namespace W000422
theorem guard : guardPass 4 2 2 box aux = true := by decide +kernel
end W000422

namespace W000522
theorem guard : guardPass 5 2 2 box aux = true := by decide +kernel
end W000522

namespace W000332
theorem guard : guardPass 3 3 2 box aux = true := by decide +kernel
end W000332

namespace W000432
theorem guard : guardPass 4 3 2 box aux = true := by decide +kernel
end W000432

namespace W000532
theorem guard : guardPass 5 3 2 box aux = true := by decide +kernel
end W000532

namespace W000442
theorem guard : guardPass 4 4 2 box aux = true := by decide +kernel
end W000442

namespace W000542
theorem guard : guardPass 5 4 2 box aux = true := by decide +kernel
end W000542

namespace W000552
theorem guard : guardPass 5 5 2 box aux = true := by decide +kernel
end W000552

namespace W000333
theorem guard : guardPass 3 3 3 box aux = true := by decide +kernel
end W000333

namespace W000433
theorem guard : guardPass 4 3 3 box aux = true := by decide +kernel
end W000433

namespace W000533
theorem guard : guardPass 5 3 3 box aux = true := by decide +kernel
end W000533

namespace W000443
theorem guard : guardPass 4 4 3 box aux = true := by decide +kernel
end W000443

namespace W000543
theorem guard : guardPass 5 4 3 box aux = true := by decide +kernel
end W000543

namespace W000553
theorem guard : guardPass 5 5 3 box aux = true := by decide +kernel
end W000553

namespace W000444
theorem guard : guardPass 4 4 4 box aux = true := by decide +kernel
end W000444

namespace W000544
theorem guard : guardPass 5 4 4 box aux = true := by decide +kernel
end W000544

namespace W000554
theorem guard : guardPass 5 5 4 box aux = true := by decide +kernel
end W000554

namespace W000555
theorem guard : guardPass 5 5 5 box aux = true := by decide +kernel
end W000555

end T17.Anchors.PlainProof
