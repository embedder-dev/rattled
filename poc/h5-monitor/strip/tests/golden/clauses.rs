//! Every kind of thing that the stripper deletes.






#[derive(Clone, Copy)]
pub struct Even {
    pub n: u8,

}


#[inline]
pub fn max(x: u8, y: u8) -> u8



{

    if x < y { y } else { x }
}

pub fn pair(a: [u8; 2]) -> Option<[u8; 2]>





{
    Some(a)
}

pub fn count(x: &mut u8)

{
    *x = x.wrapping_add(1);
}
