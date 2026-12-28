# [Research-History.md](02_Review/Research-History.md)

**Human Guidance and the Development of the Proof**  
Jiaxi Feng and Hexuan Zhang · 23 November – 28 December 2026

Our [research history](02_Review/Research-History.md) traces the search for a second structurally complete intermediate logic with the disjunction property. It links the ideas that led to the proof to the drafts in which they first appeared.

## Manuscript

[Read the paper](01_Paper/Medvedev_Uniqueness.pdf) · [Browse the LaTeX source](01_Paper/Medvedev_Uniqueness/main.tex) · [Download the source package](01_Paper/Medvedev_Uniqueness.zip)

## Research materials

The [catalogue](02_Review/Catalogue.csv) lists 196 drafts. The [proof guide](02_Review/Proof-guide.md) follows the numbering of the [first integrated draft](01_Paper/nonuniqueness.pdf). The [research notes](03_Notes/), [computations](04_Code/) and [earlier drafts](05_Earlier/) document the intermediate steps.

## Reading offline

Download and extract the repository, then open `START.html` in a browser. The paper and the indexed drafts can be read without installing any software.

The [original archive](06_Original/File-list.csv) is stored in [20 parts](06_Original/Archive-parts/). To reconstruct the ZIP and check all 468 entries in [the checksum list](SHA256SUMS.txt), run the following command from the extracted repository with Python 3.

```sh
python3 RESTORE.py
```

The command creates `06_Original/The Logic of Logical Necessity.zip`. It leaves the parts in place. Run `python3 VERIFY.py` to repeat the checks later.
