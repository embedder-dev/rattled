//! Rattle's types are linear unless they derive Drop; Rust's are not, so the stripper deletes it.




pub struct Alone {
    pub a: u8,
}

#[derive(Clone      )]
pub struct Last {
    pub b: u8,
}

#[derive(      Clone)]
pub struct First {
    pub c: u8,
}
