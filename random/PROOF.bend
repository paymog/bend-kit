import Base
import ./LAWS.bend as Laws
import ./bounded-proof.bend as Bound

def Laws.next_reference():
  {==}

def Laws.seed_splitmix32():
  {==}

def Laws.seed_stream():
  {==}

def Laws.from_state_zero():
  {==}

def Laws.below_bound(n, r, positive):
  Bound.below(n, r, positive)

def Laws.below_large():
  {==}

def Laws.range_bound(lo, hi, r, ordered):
  Bound.range(lo, hi, r, ordered)

def Laws.shuffle_nil(r):
  {==}

def Laws.shuffle_one(r):
  {==}

def Laws.shuffle_eight():
  {==}
